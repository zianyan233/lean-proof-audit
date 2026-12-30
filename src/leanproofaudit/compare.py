"""Deterministic, policy-scoped comparison of trusted Lean snapshots.

This module compares the observations exported under the *same* Lean version.
It does not prove definitional or semantic equivalence, replay the kernel, or
authenticate artifacts.  In particular, an unchanged pre-existing axiom is not
the same thing as an axiom-free proof.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterable, Mapping
from typing import Any

from .models import Declaration, InputError, Snapshot, parse_snapshot


COMPARE_SCHEMA = "leanproofaudit.compare/v1"
DEFAULT_ALLOWED_AXIOMS = ("Classical.choice", "Quot.sound", "propext")
FORBIDDEN_AXIOMS = frozenset({"sorryAx"})
_BODY_KINDS = frozenset({"definition", "opaque"})
_PRIVATE_VISIBILITY = frozenset({"private", "internal"})
_SCOPE_METADATA = (
    "axiom_scope",
    "import_scope",
    "ir_codegen_extra_constants_included",
    "proof_bodies_excluded",
    "representation",
    "visibility_scope",
)


def _validated_snapshot(value: Snapshot | Mapping[str, Any]) -> Snapshot:
    # A caller can construct a dataclass directly rather than through the JSON
    # parser. Reuse the same validator so duplicate names or invalid fields do
    # not get silently collapsed by the name indexes below.
    if isinstance(value, Snapshot):
        # Dataclasses do not enforce annotations at runtime. A malformed
        # str/dict/list field must not be normalized by to_dict() (notably,
        # list("") would silently turn an invalid axiom observation into []).
        if not isinstance(value.modules, tuple) or not isinstance(value.declarations, tuple):
            raise InputError("Snapshot modules and declarations must be tuples")
        if value.metadata is not None and not isinstance(value.metadata, Mapping):
            raise InputError("Snapshot metadata must be a mapping or None")
        for declaration in value.declarations:
            if not isinstance(declaration, Declaration):
                raise InputError("Snapshot declarations must be Declaration objects")
            if not isinstance(declaration.universe_params, tuple):
                raise InputError("Declaration universe_params must be a tuple")
            if declaration.axioms is not None and not isinstance(declaration.axioms, tuple):
                raise InputError("Declaration axioms must be a tuple or None")
        try:
            raw = value.to_dict()
        except (AttributeError, TypeError, RecursionError) as exc:
            raise InputError("malformed Snapshot object") from exc
        return parse_snapshot(raw)
    if isinstance(value, Mapping):
        return parse_snapshot(dict(value))
    raise InputError("compare expects a Snapshot or a snapshot JSON object")


def _axiom_policy(allowed_axioms: Iterable[str]) -> tuple[set[str], list[str]]:
    if isinstance(allowed_axioms, (str, bytes)):
        raise InputError("allowed_axioms must be an iterable of axiom names")
    try:
        supplied = set()
        for item in allowed_axioms:
            if (
                not isinstance(item, str)
                or not item
                or item.strip() != item
                or "\x00" in item
            ):
                raise InputError("allowed_axioms entries must be nonempty names")
            try:
                item.encode("utf-8")
            except UnicodeEncodeError as exc:
                raise InputError("allowed_axioms entries must be valid Unicode") from exc
            supplied.add(item)
    except TypeError as exc:
        raise InputError("allowed_axioms must be an iterable of axiom names") from exc
    allowed = (set(DEFAULT_ALLOWED_AXIOMS) | supplied) - FORBIDDEN_AXIOMS
    return allowed, sorted(supplied & FORBIDDEN_AXIOMS)


def _removal_policy(expected_removals: Iterable[str]) -> set[str]:
    if isinstance(expected_removals, (str, bytes, Mapping)):
        raise InputError("expected_removals must be an iterable of exact declaration names")
    names: set[str] = set()
    try:
        for name in expected_removals:
            if (not isinstance(name, str) or not name or name.strip() != name
                    or "\x00" in name):
                raise InputError("expected_removals entries must be nonempty exact names")
            try:
                name.encode("utf-8")
            except UnicodeEncodeError as exc:
                raise InputError("expected_removals entries must be valid Unicode") from exc
            if name in names:
                raise InputError("expected_removals contains duplicate names")
            names.add(name)
    except TypeError as exc:
        raise InputError("expected_removals must be an iterable of exact declaration names") from exc
    return names


def _identity(declaration: Declaration) -> dict[str, str]:
    return {
        "module": declaration.module,
        "kind": declaration.kind,
        "visibility": declaration.visibility,
    }


def compare(
    baseline: Snapshot | Mapping[str, Any],
    candidate: Snapshot | Mapping[str, Any],
    *,
    strict_private: bool = False,
    strict_axioms: bool = False,
    allowed_axioms: Iterable[str] = DEFAULT_ALLOWED_AXIOMS,
    expected_removals: Iterable[str] = (),
) -> dict[str, Any]:
    """Compare selected declarations and reachable-axiom changes.

    The default policy protects previously public declarations; changes to
    private/internal declarations are reported but do not by themselves fail
    that API policy. Unknown visibility still stops verification. The axiom
    delta policy applies to *all* candidate declarations, including private
    ones. ``strict_axioms=True`` also rejects any disallowed dependency already
    present in the candidate, even if unchanged from the baseline.
    ``allowed_axioms`` adds names to the default three-axiom allowlist;
    ``sorryAx`` can never be allowed. ``expected_removals`` names exact,
    intentional declaration removals, allowing only the named removal
    findings. Each name must occur in the baseline and be absent in the
    candidate; stale or unmatched expectations fail. All observation,
    other structural-change and axiom checks still apply.

    An observed policy violation yields ``fail``, unless required observations
    are unknown or the snapshots are incompatible, which yields
    ``indeterminate``. Both kinds of findings remain in the report. Existing
    disallowed axiom dependencies are reported separately as advisory findings
    by default, or as violations in strict axiom mode. An empty observation
    for a selected module cannot establish that its declarations were covered.
    """
    if not isinstance(strict_private, bool):
        raise InputError("strict_private must be a boolean")
    if not isinstance(strict_axioms, bool):
        raise InputError("strict_axioms must be a boolean")
    base = _validated_snapshot(baseline)
    new = _validated_snapshot(candidate)
    allowed, ignored_allowlist = _axiom_policy(allowed_axioms)
    expected = _removal_policy(expected_removals)

    changes: list[dict[str, Any]] = []
    counts = {
        "baseline_declarations": len(base.declarations),
        "candidate_declarations": len(new.declarations),
        "common_declarations": 0,
        "added_declarations": 0,
        "removed_declarations": 0,
        "expected_removed_declarations": 0,
        "unmatched_expected_removals": 0,
        "checked_old_declarations": 0,
        "private_old_declarations_ignored": 0,
        "body_representations_compared": 0,
        "body_representations_ignored_private": 0,
        "body_representations_unavailable": 0,
        "body_representations_not_applicable": 0,
        "body_representations_not_comparable": 0,
        "proof_bodies_out_of_scope": 0,
        "axiom_sets_compared": 0,
        "axiom_sets_unavailable": 0,
        "violations": 0,
        "indeterminate": 0,
        "informational": 0,
    }

    def add(
        name: str,
        module: str,
        category: str,
        severity: str,
        before: Any,
        after: Any,
    ) -> None:
        changes.append(
            {
                "name": name,
                "module": module,
                "category": category,
                "severity": severity,
                "before": before,
                "after": after,
            }
        )
        counter = {
            "violation": "violations",
            "indeterminate": "indeterminate",
            "info": "informational",
        }[severity]
        counts[counter] += 1

    def finish(comparison_performed: bool) -> dict[str, Any]:
        if counts["indeterminate"]:
            result = "indeterminate"
        elif counts["violations"]:
            result = "fail"
        else:
            result = "pass"
        return {
            "schema": COMPARE_SCHEMA,
            "result": result,
            "comparison_performed": comparison_performed,
            "baseline": {"lean_version": base.lean_version, "modules": list(base.modules)},
            "candidate": {"lean_version": new.lean_version, "modules": list(new.modules)},
            "policy": {
                "strict_private": strict_private,
                "strict_axioms": strict_axioms,
                "old_declarations": "all" if strict_private else "public_or_unknown",
                "allowed_axioms": sorted(allowed),
                "non_overridable_axioms": sorted(FORBIDDEN_AXIOMS),
                "ignored_allowlist_entries": ignored_allowlist,
                "expected_removals": sorted(expected),
                "axiom_scope": (
                    "all_reachable_dependencies_per_candidate_declaration"
                    if strict_axioms else "new_reachable_dependencies_per_candidate_declaration"
                ),
                "new_declarations": "allowed_subject_to_observation_and_axiom_policy",
                "comparison": "exact_same_toolchain_representation",
            },
            "counts": counts,
            "changes": sorted(changes, key=lambda row: (row["name"], row["category"], row["module"])),
            "limitations": [
                "A pass means only that the requested comparison policy passed.",
                "Equal representations do not establish semantic equivalence or theorem soundness.",
                "Expected removals are explicit policy exceptions, not backwards compatibility.",
                "Theorem bodies, unexported metadata and unmodeled computational behavior are not checked.",
                ("Strict axiom policy covers all observed candidate declarations, not unobserved declarations or artifacts."
                 if strict_axioms else
                 "Pre-existing disallowed reachable axioms are advisory, not certified as acceptable."),
                "Snapshot observations do not establish completeness or authenticity of the selected module inventory.",
                "No kernel replay, artifact authentication, or sandboxing is performed by compare.",
            ],
        }

    # Never compare representation strings across versions or different
    # selected module scopes. Such strings need not be comparable at all.
    if base.lean_version != new.lean_version:
        add("", "", "lean_version_mismatch", "indeterminate", base.lean_version, new.lean_version)
    if base.modules != new.modules:
        add("", "", "modules_mismatch", "indeterminate", list(base.modules), list(new.modules))
    # A version match is not sufficient if two exporters describe different
    # representations or observation scopes. Missing on both sides is valid
    # in the synthetic v1 data contract; missing on one side is not equality.
    old_meta = base.metadata or {}
    new_meta = new.metadata or {}
    scope_differences = [key for key in _SCOPE_METADATA if old_meta.get(key) != new_meta.get(key)]
    if scope_differences:
        add("", "", "snapshot_scope_mismatch", "indeterminate",
            {key: old_meta.get(key) for key in scope_differences},
            {key: new_meta.get(key) for key in scope_differences})
    if counts["indeterminate"]:
        return finish(False)

    base_module_counts = Counter(item.module for item in base.declarations)
    new_module_counts = Counter(item.module for item in new.declarations)
    for module in base.modules:
        before, after = base_module_counts[module], new_module_counts[module]
        if before == 0 or after == 0:
            add("", module, "empty_selected_module", "indeterminate", before, after)

    base_by_name = {item.name: item for item in base.declarations}
    new_by_name = {item.name: item for item in new.declarations}
    base_names = set(base_by_name)
    new_names = set(new_by_name)
    counts["common_declarations"] = len(base_names & new_names)
    counts["added_declarations"] = len(new_names - base_names)
    removed_names = base_names - new_names
    counts["removed_declarations"] = len(removed_names)
    counts["expected_removed_declarations"] = len(expected & removed_names)
    unmatched = expected - removed_names
    counts["unmatched_expected_removals"] = len(unmatched)
    for name in sorted(unmatched):
        old = base_by_name.get(name)
        current = new_by_name.get(name)
        # A typo, stale exception, or newly added/reintroduced declaration
        # cannot satisfy an exact removal request.
        module = old.module if old is not None else current.module if current is not None else ""
        add(name, module, "expected_removal_not_observed", "violation",
            _identity(old) if old is not None else None,
            _identity(current) if current is not None else None)

    for name in sorted(base_names | new_names):
        old = base_by_name.get(name)
        current = new_by_name.get(name)
        # At least one side exists because name is in the union.
        module = current.module if current is not None else old.module
        protected = old is not None and (strict_private or old.visibility not in _PRIVATE_VISIBILITY)
        severity = "violation" if protected else "info"
        if old is not None:
            counter = "checked_old_declarations" if protected else "private_old_declarations_ignored"
            counts[counter] += 1

        if old is None:
            add(name, module, "declaration_added", "info", None, _identity(current))
        elif current is None:
            if name in expected:
                add(name, module, "expected_declaration_removed", "info", _identity(old), None)
            else:
                add(name, module, "declaration_removed", severity, _identity(old), None)

        old_visibility = old.visibility if old is not None else None
        new_visibility = current.visibility if current is not None else None
        if "unknown" in (old_visibility, new_visibility):
            add(name, module, "visibility_unavailable", "indeterminate", old_visibility, new_visibility)

        old_kind = old.kind if old is not None else None
        new_kind = current.kind if current is not None else None
        if "other" in (old_kind, new_kind):
            add(name, module, "kind_unavailable", "indeterminate", old_kind, new_kind)

        old_type = old.type_repr if old is not None else None
        new_type = current.type_repr if current is not None else None
        type_missing = (old is not None and old_type is None) or (current is not None and new_type is None)
        if type_missing:
            add(name, module, "type_unavailable", "indeterminate", old_type, new_type)

        if old is not None and current is not None:
            for category, before, after in (
                ("module_changed", old.module, current.module),
                ("kind_changed", old.kind, current.kind),
                ("universe_params_changed", list(old.universe_params), list(current.universe_params)),
                ("type_changed", old_type, new_type),
                ("visibility_changed", old.visibility, current.visibility),
            ):
                if category == "type_changed" and type_missing:
                    continue
                if before != after:
                    add(name, module, category, severity, before, after)

        # Null proof bodies are deliberately outside this contract. In
        # contrast, null definition/opaque bodies cannot establish that an
        # observed implementation was retained. For inherently value-less
        # kinds, two absent representations need no comparison.
        old_value = old.value_repr if old is not None else None
        new_value = current.value_repr if current is not None else None
        body_required_missing = any(
            item is not None and item.kind in _BODY_KINDS and item.value_repr is None
            for item in (old, current)
        )
        both = old is not None and current is not None
        same_kind = both and old.kind == current.kind
        theorem_only = all(item.kind == "theorem" for item in (old, current) if item is not None)

        if theorem_only:
            counts["proof_bodies_out_of_scope"] += 1
            if both and old_value is not None and new_value is not None and old_value != new_value:
                add(name, module, "proof_body_changed", "info", old_value, new_value)
        elif body_required_missing or (
            same_kind and ((old_value is None) != (new_value is None))
        ):
            counts["body_representations_unavailable"] += 1
            add(name, module, "value_unavailable", "indeterminate", old_value, new_value)
        elif not both or not same_kind:
            counts["body_representations_not_comparable"] += 1
        elif old_value is None and new_value is None:
            counts["body_representations_not_applicable"] += 1
        else:
            assert old_value is not None and new_value is not None
            if protected:
                counts["body_representations_compared"] += 1
            else:
                counts["body_representations_ignored_private"] += 1
            if old_value != new_value:
                add(name, module, "value_changed", severity, old_value, new_value)

        # An unavailable baseline axiom set differs from an empty one. Do
        # not assert that a dependency is novel when the baseline is unknown.
        # Removed declarations have no candidate dependencies to certify.
        old_axioms = old.axioms if old is not None else ()
        new_axioms = current.axioms if current is not None else ()
        if old_axioms is None or new_axioms is None:
            counts["axiom_sets_unavailable"] += 1
            add(
                name, module, "axioms_unavailable", "indeterminate",
                None if old_axioms is None else sorted(old_axioms),
                None if new_axioms is None else sorted(new_axioms),
            )
            # The baseline is not needed to identify a known *candidate*
            # violation in strict mode. Keep the unresolved delta separately;
            # the result is still indeterminate, not a complete strict audit.
            if strict_axioms and new_axioms is not None and current is not None:
                disallowed = set(new_axioms) - allowed
                if disallowed:
                    add(name, module, "candidate_disallowed_axioms", "violation", None, sorted(disallowed))
            continue

        if current is not None:
            counts["axiom_sets_compared"] += 1
        before_axioms = set(old_axioms)
        after_axioms = set(new_axioms)
        added = after_axioms - before_axioms
        removed = before_axioms - after_axioms
        permitted = added & allowed
        disallowed = added - allowed
        existing = (before_axioms & after_axioms) - allowed
        if permitted:
            add(name, module, "new_allowed_axioms", "info", [], sorted(permitted))
        if disallowed:
            add(name, module, "new_disallowed_axioms", "violation", [], sorted(disallowed))
        if removed:
            add(name, module, "removed_axioms", "info", sorted(removed), [])
        if existing:
            add(name, module, "preexisting_disallowed_axioms",
                "violation" if strict_axioms else "info", sorted(existing), sorted(existing))

    return finish(True)


def comparison_exit_code(output: Mapping[str, Any]) -> int:
    """Translate a comparison result into the CLI's documented exit code."""
    if not isinstance(output, Mapping) or output.get("schema") != COMPARE_SCHEMA:
        raise InputError("comparison output has the wrong schema")
    result = output.get("result")
    if result == "pass":
        return 0
    if result == "fail":
        return 1
    if result == "indeterminate":
        return 2
    raise InputError("comparison output has an invalid result")
