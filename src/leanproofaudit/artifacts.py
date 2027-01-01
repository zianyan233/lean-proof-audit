"""Optional byte observations of selected artifacts in a trusted build root."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import stat
from typing import Any, Sequence

# Reuse the planner's tested cross-API metadata comparison: Windows
# path and descriptor stat calls can expose different meanings of ctime.
from .graph import _same_cross_metadata, _same_full_metadata, _windows_reparse
from .models import ARTIFACT_PARTS, InputError


def _measure(path: Path, *, required: bool) -> dict[str, Any] | None:
    """Reject redirected/nonregular files and unstable reads, without locking."""
    try:
        before = path.lstat()
    except FileNotFoundError as exc:
        if not required:
            return None
        raise InputError(f"selected primary artifact is missing: {path}") from exc
    except OSError as exc:
        raise InputError(f"cannot inspect selected artifact {path}: {exc}") from exc

    windows = os.name == "nt"
    try:
        if (not stat.S_ISREG(before.st_mode) or path.resolve(strict=True) != path
                or (windows and _windows_reparse(before))):
            raise InputError(f"selected artifact is redirected or not an ordinary file: {path}")
        # NOFOLLOW/NONBLOCK are extra guards where available, not a sandbox.
        flags = (os.O_RDONLY | getattr(os, "O_BINARY", 0)
                 | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOFOLLOW", 0)
                 | getattr(os, "O_NONBLOCK", 0))
        with os.fdopen(os.open(path, flags), "rb") as stream:
            opened = os.fstat(stream.fileno())
            if (not stat.S_ISREG(opened.st_mode)
                    or not _same_cross_metadata(opened, before, windows=windows)):
                raise InputError(f"selected artifact changed while opening: {path}")
            digest = hashlib.sha256()
            remaining = before.st_size
            while remaining:
                block = stream.read(min(remaining, 1024 * 1024))
                if not block:
                    raise InputError(f"selected artifact changed while reading: {path}")
                digest.update(block)
                remaining -= len(block)
            if stream.read(1):
                raise InputError(f"selected artifact changed while reading: {path}")
            # Compare both same-API observations (retaining ctime), then
            # cross-check the path and still-open descriptor.
            after = os.fstat(stream.fileno())
            final = path.lstat()
            if (not _same_full_metadata(opened, after, windows=windows)
                    or not _same_full_metadata(before, final, windows=windows)
                    or not _same_cross_metadata(after, final, windows=windows)
                    or path.resolve(strict=True) != path):
                raise InputError(f"selected artifact changed while reading: {path}")
    except (OSError, RuntimeError) as exc:
        raise InputError(f"cannot measure selected artifact {path}: {exc}") from exc
    return {"sha256": digest.hexdigest(), "size_bytes": before.st_size}


def selected_artifact_manifest(root: Path, modules: Sequence[str]) -> dict[str, Any]:
    """Measure present adjacent facets of exact selected module paths.

    The caller must also use the bundled exporter's actual Lean primary-path
    guard. Optional adjacent files are observations, not assertions that
    every file was consumed by Lean. No transitive modules are inspected.
    """
    measured: dict[str, Any] = {}
    for module in sorted(modules):
        parts = module.split(".")
        if (not all(parts) or any(c in module for c in ("/", "\\", ":", "\x00"))
                or any(c.isspace() for c in module)):
            raise InputError(f"invalid module name for artifact manifest: {module!r}")
        parent = root.joinpath(*parts[:-1])
        if not parent.is_relative_to(root):
            raise InputError(f"selected artifact path escapes expected module root: {module}")
        observations = {}
        for part in ARTIFACT_PARTS:
            path = parent / (parts[-1] + "." + part)
            observed = _measure(path, required=(part == "olean"))
            if observed is not None:
                observations[part] = observed
        measured[module] = observations
    return {"algorithm": "sha256", "modules": measured}
