"""Strict JSON boundary and immutable representation of version-1 snapshots.

Parsing validates the format, not the truth or completeness of a snapshot.
Unknown data (e.g. an unavailable axiom list) stays unknown.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import json
import math
import re
from pathlib import Path
from types import MappingProxyType
from typing import Any, Mapping

SNAPSHOT_SCHEMA = "leanproofaudit.snapshot/v1"
KINDS = frozenset({
    "theorem", "definition", "opaque", "axiom", "inductive",
    "constructor", "recursor", "quotient", "other",
})
VISIBILITIES = frozenset({"public", "private", "internal", "unknown"})
MAX_JSON_BYTES = 64 * 1024 * 1024
ARTIFACT_PARTS = ("olean", "olean.server", "olean.private", "ir.sig", "ir")

_TOP_KEYS = frozenset({"schema", "lean_version", "modules", "declarations"})
_DECL_KEYS = frozenset({
    "name", "module", "kind", "visibility", "universe_params",
    "type_repr", "value_repr", "axioms",
})


class InputError(ValueError):
    """Malformed, unsupported, incomplete, or unreadable input."""


def _keys(value: Any, required: frozenset[str], where: str,
          optional: frozenset[str] = frozenset()) -> Mapping[str, Any]:
    if not isinstance(value, Mapping):
        raise InputError(f"{where} must be an object")
    missing = required - set(value)
    extra = set(value) - required - optional
    if missing:
        raise InputError(f"{where} missing keys: {', '.join(sorted(missing))}")
    if extra:
        raise InputError(f"{where} unexpected keys: {', '.join(sorted(map(str, extra)))}")
    return value


def _string(value: Any, where: str) -> str:
    if not isinstance(value, str) or not value.strip() or "\x00" in value:
        raise InputError(f"{where} must be a nonempty string without NUL")
    # JSON can contain isolated surrogate escapes, which are not Unicode scalar
    # values and cannot be serialized deterministically as UTF-8.
    try:
        value.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise InputError(f"{where} is not valid Unicode") from exc
    return value


def _strings(value: Any, where: str, *, ordered: bool = False,
             nonempty: bool = False) -> tuple[str, ...]:
    if not isinstance(value, list):
        raise InputError(f"{where} must be an array")
    values = tuple(_string(v, f"{where}[{i}]") for i, v in enumerate(value))
    if nonempty and not values:
        raise InputError(f"{where} must not be empty")
    if len(set(values)) != len(values):
        raise InputError(f"{where} contains duplicate names")
    if not ordered and values != tuple(sorted(values)):
        raise InputError(f"{where} must be sorted")
    return values


def _freeze_json(value: Any, where: str, depth: int = 0) -> Any:
    if depth > 64:
        raise InputError(f"{where} metadata nesting exceeds 64 levels")
    if isinstance(value, Mapping):
        frozen = {}
        for key, val in value.items():
            if not isinstance(key, str):
                raise InputError(f"{where} metadata object keys must be strings")
            try:
                key.encode("utf-8")
            except UnicodeEncodeError as exc:
                raise InputError(f"{where} metadata key is not valid Unicode") from exc
            frozen[key] = _freeze_json(val, where, depth + 1)
        return MappingProxyType(frozen)
    if isinstance(value, list):
        return tuple(_freeze_json(v, where, depth + 1) for v in value)
    if isinstance(value, str):
        try:
            value.encode("utf-8")
        except UnicodeEncodeError as exc:
            raise InputError(f"{where} metadata string is not valid Unicode") from exc
        return value
    if value is None or isinstance(value, (bool, int)):
        return value
    if isinstance(value, float) and math.isfinite(value):
        return value
    raise InputError(f"{where} metadata contains a value outside JSON")


def _thaw_json(value: Any) -> Any:
    if isinstance(value, Mapping):
        return {k: _thaw_json(v) for k, v in value.items()}
    if isinstance(value, tuple):
        return [_thaw_json(v) for v in value]
    return value


@dataclass(frozen=True)
class Declaration:
    name: str
    module: str
    kind: str
    visibility: str
    universe_params: tuple[str, ...]
    type_repr: str
    value_repr: str | None
    axioms: tuple[str, ...] | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "module": self.module,
            "kind": self.kind,
            "visibility": self.visibility,
            "universe_params": list(self.universe_params),
            "type_repr": self.type_repr,
            "value_repr": self.value_repr,
            "axioms": None if self.axioms is None else list(self.axioms),
        }


@dataclass(frozen=True)
class Snapshot:
    lean_version: str
    modules: tuple[str, ...]
    declarations: tuple[Declaration, ...]
    metadata: Mapping[str, Any] | None = None
    schema: str = SNAPSHOT_SCHEMA

    def to_dict(self) -> dict[str, Any]:
        data: dict[str, Any] = {
            "schema": self.schema,
            "lean_version": self.lean_version,
            "modules": list(self.modules),
            "declarations": [d.to_dict() for d in self.declarations],
        }
        if self.metadata is not None:
            data["metadata"] = _thaw_json(self.metadata)
        return data


def parse_snapshot(value: Any) -> Snapshot:
    """Validate a decoded snapshot; do not silently normalize malformed records."""
    obj = _keys(value, _TOP_KEYS, "snapshot", frozenset({"metadata"}))
    if obj["schema"] != SNAPSHOT_SCHEMA:
        raise InputError(f"unsupported snapshot schema; expected {SNAPSHOT_SCHEMA}")
    version = _string(obj["lean_version"], "lean_version")
    if version.strip() != version or version.casefold() in {
        "unknown", "unavailable", "none", "null",
    }:
        raise InputError("lean_version must identify a specific toolchain")
    modules = _strings(obj["modules"], "modules", nonempty=True)
    module_set = set(modules)
    if not isinstance(obj["declarations"], list):
        raise InputError("declarations must be an array")

    declarations = []
    for index, raw in enumerate(obj["declarations"]):
        where = f"declarations[{index}]"
        row = _keys(raw, _DECL_KEYS, where)
        name = _string(row["name"], f"{where}.name")
        module = _string(row["module"], f"{where}.module")
        if module not in module_set:
            raise InputError(f"{where}.module is not one of the selected modules")
        kind = _string(row["kind"], f"{where}.kind")
        visibility = _string(row["visibility"], f"{where}.visibility")
        if kind not in KINDS:
            raise InputError(f"{where}.kind is unsupported")
        if visibility not in VISIBILITIES:
            raise InputError(f"{where}.visibility is unsupported")
        params = _strings(row["universe_params"], f"{where}.universe_params", ordered=True)
        type_repr = _string(row["type_repr"], f"{where}.type_repr")
        body = row["value_repr"]
        if body is not None:
            body = _string(body, f"{where}.value_repr")
        axioms = row["axioms"]
        if axioms is not None:
            axioms = _strings(axioms, f"{where}.axioms")
        declarations.append(Declaration(name, module, kind, visibility, params, type_repr,
                                        body, axioms))

    names = [d.name for d in declarations]
    if len(set(names)) != len(names):
        raise InputError("declarations contains duplicate names")
    if names != sorted(names):
        raise InputError("declarations must be sorted by name")

    metadata = None
    if "metadata" in obj:
        if not isinstance(obj["metadata"], Mapping):
            raise InputError("metadata must be an object")
        metadata = _freeze_json(obj["metadata"], "metadata")
        # The exporter reserves these two fields for toolchain identity.
        # Optional metadata cannot contradict the required version string.
        if "commit" in metadata:
            commit = _string(metadata["commit"], "metadata.commit")
            if not re.fullmatch(r"[0-9a-f]{7,64}", commit) or not version.endswith("+" + commit):
                raise InputError("metadata.commit contradicts lean_version")
        if "release_version" in metadata:
            release = _string(metadata["release_version"], "metadata.release_version")
            if version != release and not version.startswith(release + "+"):
                raise InputError("metadata.release_version contradicts lean_version")
        for key in ("representation", "visibility_scope", "axiom_scope", "import_scope"):
            if key in metadata:
                _string(metadata[key], f"metadata.{key}")
        for key in ("proof_bodies_excluded", "ir_codegen_extra_constants_included"):
            if key in metadata and type(metadata[key]) is not bool:
                raise InputError(f"metadata.{key} must be boolean")
        if "module_declaration_counts" in metadata:
            counts = metadata["module_declaration_counts"]
            actual = Counter(d.module for d in declarations)
            if (not isinstance(counts, Mapping) or set(counts) != module_set
                    or any(type(n) is not int or n < 0 for n in counts.values())):
                raise InputError("metadata.module_declaration_counts must contain every selected module "
                                 "with a nonnegative integer count")
            if any(counts[module] != actual[module] for module in modules):
                raise InputError("metadata.module_declaration_counts disagrees with emitted declarations")
        if "selected_artifact_manifest" in metadata:
            manifest = _keys(metadata["selected_artifact_manifest"],
                             frozenset({"algorithm", "modules"}),
                             "metadata.selected_artifact_manifest")
            if manifest["algorithm"] != "sha256":
                raise InputError("selected artifact manifest algorithm must be sha256")
            measured = manifest["modules"]
            if not isinstance(measured, Mapping) or set(measured) != module_set:
                raise InputError("selected artifact manifest must contain every selected module")
            for module in modules:
                facets = _keys(measured[module], frozenset({"olean"}),
                               f"selected artifact manifest for {module}",
                               frozenset(ARTIFACT_PARTS) - {"olean"})
                for part, details in facets.items():
                    item = _keys(details, frozenset({"sha256", "size_bytes"}),
                                 f"selected artifact manifest for {module}.{part}")
                    digest = item["sha256"]
                    if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
                        raise InputError("selected artifact manifest digest must be lowercase SHA-256")
                    if type(item["size_bytes"]) is not int or item["size_bytes"] < 0:
                        raise InputError("selected artifact manifest size must be a nonnegative integer")
    return Snapshot(version, modules, tuple(declarations), metadata)


def _object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = {}
    for key, value in pairs:
        if key in result:
            raise InputError(f"duplicate JSON object key: {key!r}")
        result[key] = value
    return result


def _invalid_number(value: str) -> None:
    raise InputError(f"non-JSON number: {value}")


def parse_snapshot_json(data: bytes | str) -> Snapshot:
    """Decode UTF-8 JSON, rejecting duplicate keys, NaN and trailing data."""
    try:
        if isinstance(data, bytes):
            if len(data) > MAX_JSON_BYTES:
                raise InputError("snapshot exceeds the 64 MiB input limit")
            data = data.decode("utf-8", errors="strict")
        elif not isinstance(data, str):
            raise InputError("snapshot JSON must be bytes or text")
        elif len(data.encode("utf-8")) > MAX_JSON_BYTES:
            raise InputError("snapshot exceeds the 64 MiB input limit")
        raw = json.loads(data, object_pairs_hook=_object_pairs,
                         parse_constant=_invalid_number)
        return parse_snapshot(raw)
    except InputError:
        raise
    except (ValueError, RecursionError) as exc:
        # Python's decoder can also raise a plain ValueError (for example,
        # the integer-string digit guard on Python 3.11+).
        raise InputError(f"invalid snapshot JSON: {exc}") from exc


def load_snapshot(path: str | Path) -> Snapshot:
    """Load a bounded snapshot file, then apply the strict schema."""
    path = Path(path)
    try:
        if not path.is_file():
            raise InputError(f"not a snapshot file: {path}")
        with path.open("rb") as stream:
            data = stream.read(MAX_JSON_BYTES + 1)
    except OSError as exc:
        raise InputError(f"could not read snapshot {path}: {exc}") from exc
    return parse_snapshot_json(data)
