"""Conservative Lean 4 explicit source-import planning.

This scanner does not invoke Lean, evaluate commands, inspect compiled modules,
or reproduce Lake's module resolver. A complete plan describes the specified
source roots and the supported *header* syntax only.
"""

from __future__ import annotations

import codecs
import os
import re
import stat
from array import array
from bisect import bisect_left
from collections import defaultdict, deque
from dataclasses import dataclass, field
from graphlib import TopologicalSorter
from pathlib import Path, PurePath
from typing import Iterable

SCHEMA = "leanproofaudit.plan/v1"
_HEADER_BYTES = 2 * 1024 * 1024
_HEADER_IMPORT_LIMIT = 50_000
_HEADER_ISSUE_LIMIT = 32
_BLOCK_DELIMITER = re.compile(r"/-|-/")
_IGNORED = frozenset({".git", ".lake"})
_HEADER_KEYWORDS = frozenset({"module", "prelude", "import", "all",
                              "public", "meta", "private"})
_MODIFIERS = frozenset({"public", "meta", "private"})
# Recognizable starts of the body, not a parser for the Lean command language.
_BODY_STARTS = frozenset({
    "abbrev", "axiom", "class", "coinductive", "def", "deriving", "elab",
    "elab_rules", "end", "example", "export", "inductive", "infix",
    "infixl", "infixr", "initialize", "instance", "lemma", "local",
    "macro", "macro_rules", "mutual", "namespace", "noncomputable",
    "notation", "opaque", "open", "partial", "postfix", "prefix",
    "protected", "register_option", "scoped", "section", "set_option",
    "structure", "syntax", "theorem", "universe", "universes", "unsafe",
    "variable", "variables", "attribute", "builtin_initialize",
    "declare_syntax_cat", "include", "omit", "unif_hint", "alias",
})
_RESERVED = _BODY_STARTS | _HEADER_KEYWORDS


def _id_first(ch: str) -> bool:
    """Recognize a conservative Lean identifier alphabet.

    The non-ASCII ranges reflect Lean 4's documented/implemented identifier
    alphabet, rather than Python's different Unicode identifier rules.
    Unrecognized input is reported instead of guessed.
    """
    n = ord(ch)
    if "A" <= ch <= "Z" or "a" <= ch <= "z" or ch == "_":
        return True
    if 0x391 <= n <= 0x3FB:
        return n not in {0x3A0, 0x3A3, 0x3AA, 0x3AB, 0x3AC,
                         0x3AD, 0x3AE, 0x3AF, 0x3B0, 0x3BB}
    return (0x1F00 <= n <= 0x1FFE or 0x2100 <= n <= 0x214F
            or 0x1D49C <= n <= 0x1D59F or 0x100 <= n <= 0x17F
            or (0xC0 <= n <= 0xFF and n not in {0xD7, 0xF7}))


def _id_rest(ch: str) -> bool:
    n = ord(ch)
    return (_id_first(ch) or "0" <= ch <= "9" or ch in "'!?"
            or 0x2080 <= n <= 0x2089 or 0x2090 <= n <= 0x209C
            or 0x1D62 <= n <= 0x1D6A or n == 0x2C7C)


def _safe_component(part: str) -> bool:
    return (part not in {"", ".", ".."}
            and not any(ch in part for ch in "/\\\x00\r\n«»")
            and all(32 <= ord(ch) != 127 and not 0xD800 <= ord(ch) <= 0xDFFF
                    for ch in part))


def _render_component(part: str) -> str:
    if not _safe_component(part):
        raise ValueError("unsupported module path component")
    if (_id_first(part[0]) and all(_id_rest(c) for c in part[1:])
            and part not in _RESERVED):
        return part
    return f"«{part}»"


def _render_name(parts: Iterable[str]) -> str:
    return ".".join(_render_component(p) for p in parts)


@dataclass
class _Header:
    imports: list[dict] = field(default_factory=list)
    issues: list[tuple[str, str]] = field(default_factory=list)
    module_mode: bool = False
    prelude: bool = False


class _Scanner:
    def __init__(self, text: str, truncated: bool = False):
        self.text = text.replace("\r\n", "\n")
        self.pos = 0
        self.truncated = truncated
        self.header = _Header()
        self._newlines: array | None = None

    def _line(self, pos: int | None = None) -> int:
        if self._newlines is None:
            self._newlines = array('I', (i for i, ch in enumerate(self.text) if ch == '\n'))
        return bisect_left(self._newlines, self.pos if pos is None else pos) + 1

    def issue(self, code: str, message: str, pos: int | None = None) -> None:
        if len(self.header.issues) < _HEADER_ISSUE_LIMIT:
            self.header.issues.append((code, f"line {self._line(pos)}: {message}"))
        elif len(self.header.issues) == _HEADER_ISSUE_LIMIT:
            self.header.issues.append(("header_issue_limit",
                                       "further source-header issues omitted"))

    def _block(self) -> bool:
        """Advance over one nested block comment, including doc comments."""
        start = self.pos
        self.pos += 2
        depth = 1
        for delimiter in _BLOCK_DELIMITER.finditer(self.text, self.pos):
            self.pos = delimiter.end()
            if delimiter.group() == "/-":
                depth += 1
            else:
                depth -= 1
                if depth == 0:
                    return True
        self.pos = len(self.text)
        self.issue("header_truncated" if self.truncated else "unterminated_comment",
                   "comment reaches the end of the inspected text", start)
        return False

    def skip(self) -> None:
        """Ordinary whitespace/comments only; doc comments start the body."""
        while self.pos < len(self.text):
            ch = self.text[self.pos]
            if ch in " \n":
                self.pos += 1
            elif ch.isspace():
                # Lean rejects tabs and isolated CR in its header parser.
                # Continue collecting known edges, but do not certify this.
                self.issue("unsupported_whitespace", "nonstandard header whitespace")
                self.pos += 1
            elif self.text.startswith("--", self.pos):
                end = self.text.find("\n", self.pos)
                self.pos = len(self.text) if end < 0 else end + 1
            elif (self.text.startswith("/-", self.pos)
                  and not self.is_doc()):
                if not self._block():
                    return
            else:
                return

    def is_doc(self) -> bool:
        return (self.text.startswith("/--", self.pos)
                or self.text.startswith("/-!", self.pos))

    def word(self) -> str | None:
        """Peek one *unescaped*, undotted word at the current position."""
        i = self.pos
        if i >= len(self.text) or not _id_first(self.text[i]):
            return None
        i += 1
        while i < len(self.text) and _id_rest(self.text[i]):
            i += 1
        if i < len(self.text) and self.text[i] == ".":
            return None
        return self.text[self.pos:i]

    def take_word(self, word: str) -> None:
        assert self.word() == word
        self.pos += len(word)
        self.skip()

    def name(self) -> str | None:
        """Read a qualified name, treating each guillemet component distinctly."""
        start = self.pos
        parts: list[str] = []
        while True:
            i = self.pos
            if i >= len(self.text):
                self.issue("header_truncated" if self.truncated else "missing_module_name",
                           "expected an imported module name", start)
                return None
            if self.text[i] == "«":
                end = self.text.find("»", i + 1)
                if end < 0:
                    self.issue("header_truncated" if self.truncated else "invalid_module_name",
                               "unterminated escaped identifier", i)
                    self.pos = len(self.text)
                    return None
                part = self.text[i + 1:end]
                self.pos = end + 1
            elif _id_first(self.text[i]):
                i += 1
                while i < len(self.text) and _id_rest(self.text[i]):
                    i += 1
                part = self.text[self.pos:i]
                self.pos = i
                if part in _RESERVED and not parts and (
                        i == len(self.text) or self.text[i] != "."):
                    self.issue("invalid_module_name",
                               "unescaped keyword where a module name is expected", start)
                    return None
            else:
                self.issue("invalid_module_name",
                           "unrecognized module identifier syntax", i)
                return None
            if not _safe_component(part):
                self.issue("invalid_module_name",
                           "unsupported or unsafe module path component", start)
                return None
            parts.append(part)
            if self.pos >= len(self.text) or self.text[self.pos] != ".":
                break
            self.pos += 1
        if self.truncated and self.pos == len(self.text):
            self.issue("header_truncated",
                       "imported identifier may continue past the byte limit", start)
            return None
        # A character adjacent to an identifier that cannot be trivia or
        # punctuation beginning a recognizable command is ambiguous.
        if self.pos < len(self.text):
            ch = self.text[self.pos]
            if not (ch.isspace() or ch in "#@" or
                    self.text.startswith(("--", "/-"), self.pos)):
                self.issue("invalid_module_name",
                           "unexpected character after imported module name")
        return _render_name(parts)

    def parse(self) -> _Header:
        self.skip()
        if self.word() == "module":
            self.take_word("module")
            self.header.module_mode = True
        if self.word() == "prelude":
            self.take_word("prelude")
            self.header.prelude = True
        while self.pos < len(self.text):
            if self.is_doc():
                # Documentation comments are actual commands in Lean, not
                # header trivia. Detect a common illegal late-import pattern.
                while self.is_doc():
                    if not self._block():
                        return self.header
                    self.skip()
                if self.word() in {"module", "prelude", "import"}:
                    self.issue("late_header", "header directive after body documentation")
                elif self.word() in _MODIFIERS:
                    saved = self.pos
                    while self.word() in _MODIFIERS:
                        self.take_word(self.word())
                    if self.word() == "import":
                        self.issue("late_header", "import after body documentation", saved)
                return self.header
            start = self.pos
            modifiers: list[str] = []
            while (word := self.word()) in _MODIFIERS:
                modifiers.append(word)
                self.take_word(word)
                if len(modifiers) > 8:
                    self.issue("unsupported_import_modifiers",
                               "too many consecutive header modifiers", start)
                    return self.header
            word = self.word()
            if word == "import":
                self.take_word("import")
                if self.word() == "all":
                    modifiers.append("all")
                    self.take_word("all")
                if (modifiers != [m for m in ("public", "meta", "all") if m in modifiers]
                        or (not self.header.module_mode and modifiers)
                        or ("public" in modifiers and "all" in modifiers)):
                    self.issue("unsupported_import_modifiers",
                               "modifier combination is not supported by the Lean 4 header subset",
                               start)
                name = self.name()
                if name is None:
                    return self.header
                if len(self.header.imports) == _HEADER_IMPORT_LIMIT:
                    self.issue("header_import_limit", "too many header imports", start)
                    return self.header
                self.header.imports.append({
                    "module": name, "modifiers": modifiers, "line": self._line(start)
                })
                self.skip()
            elif word in {"module", "prelude"}:
                self.issue("misplaced_header_directive",
                           "module/prelude directive outside its header position", start)
                self.take_word(word)
            elif word in _BODY_STARTS or (
                    self.pos < len(self.text)
                    and self.text[self.pos] in "#@"):
                # We are not validating the body's syntax.
                return self.header
            elif self.pos >= len(self.text):
                self.issue("header_truncated" if self.truncated else "incomplete_header",
                           "modifier without recognized directive or command", start)
                return self.header
            else:
                self.issue("unrecognized_header_boundary",
                           "cannot distinguish an unsupported header from a body command",
                           start)
                return self.header
        if self.truncated:
            self.issue("header_truncated",
                       "no body boundary within the source-header byte limit")
        return self.header


def _normalized_name(value: str) -> str | None:
    scanner = _Scanner(value)
    name = scanner.name()
    if scanner.header.issues or scanner.pos != len(scanner.text):
        return None
    return name


def _under(path: Path, root: Path) -> bool:
    try:
        path.relative_to(root)
        return True
    except ValueError:
        return False


def _metadata(st: os.stat_result) -> tuple:
    return (st.st_dev, st.st_ino, st.st_mode, st.st_size,
            st.st_mtime_ns, st.st_ctime_ns)


def _windows_reparse(st: os.stat_result) -> bool:
    return bool(getattr(st, "st_file_attributes", 0)
                & stat.FILE_ATTRIBUTE_REPARSE_POINT)


def _ordinary_windows_alias_root(raw: Path, canonical: Path) -> bool:
    """Allow an explicit root's alternate spelling only for ordinary directories."""
    if any(not p.is_absolute() or ".." in p.parts for p in (raw, canonical)):
        return False
    try:
        # Inspect selected root ancestors, never a changed-file path. Check
        # the ancestors first to avoid traversing an observed reparse point.
        for ancestor in (*reversed(raw.parents), raw):
            st = ancestor.lstat()
            if not stat.S_ISDIR(st.st_mode) or _windows_reparse(st):
                return False
        resolved = canonical.lstat()
        return (stat.S_ISDIR(resolved.st_mode) and not _windows_reparse(resolved)
                and st.st_ino != 0 and resolved.st_ino != 0
                and (st.st_dev, st.st_ino) == (resolved.st_dev, resolved.st_ino))
    except (OSError, RuntimeError):
        # Do not expand the accepted spelling if the ancestor or its identity
        # is unavailable. The independently validated canonical root remains.
        return False


def _selected_root_alias(path: PurePath, raw_root: PurePath,
                         canonical_root: PurePath) -> PurePath | None:
    """Translate an exact, explicitly selected root prefix lexically only."""
    if any(not p.is_absolute() or ".." in p.parts
           for p in (path, raw_root, canonical_root)):
        return None
    # PureWindowsPath.relative_to/equality is case-insensitive. Comparing
    # the component strings preserves the supplied spelling and suffix.
    prefix = raw_root.parts
    if path.parts[:len(prefix)] != prefix:
        return None
    suffix = path.parts[len(prefix):]
    if not suffix:
        return None
    mapped = canonical_root.joinpath(*suffix)
    if mapped.parts != canonical_root.parts + suffix:
        return None
    return mapped


def _windows_content_metadata(st: os.stat_result) -> tuple:
    # Windows CPython may expose creation time as lstat().st_ctime and actual
    # metadata-change time as fstat().st_ctime. Compare the unambiguous birth
    # time across APIs when available. Legacy CPython before 3.12 exposed
    # creation time through ctime in both APIs. The presence marker prevents
    # comparing an available birthtime to an ambiguous fallback.
    birthtime = getattr(st, "st_birthtime_ns", None)
    return (st.st_mode, st.st_size, st.st_mtime_ns,
            birthtime is not None,
            st.st_ctime_ns if birthtime is None else birthtime)


def _same_cross_metadata(left: os.stat_result, right: os.stat_result,
                         *, windows: bool) -> bool:
    """Compare path and descriptor observations without dropping file identity."""
    if not windows:
        return _metadata(left) == _metadata(right)
    return (left.st_ino != 0 and right.st_ino != 0
            and (left.st_dev, left.st_ino) == (right.st_dev, right.st_ino)
            and not _windows_reparse(left) and not _windows_reparse(right)
            and _windows_content_metadata(left) == _windows_content_metadata(right))


def _same_full_metadata(left: os.stat_result, right: os.stat_result,
                        *, windows: bool) -> bool:
    """Same-API observations retain ctime as well as identity and birthtime."""
    return (_metadata(left) == _metadata(right)
            and (not windows or _same_cross_metadata(left, right, windows=True)))


def _same_windows_entry_metadata(scanned: os.stat_result, fresh: os.stat_result) -> bool:
    """Only the Windows DirEntry observation may omit the identity pair."""
    return (fresh.st_ino != 0
            and ((scanned.st_dev, scanned.st_ino) == (0, 0)
                 or (scanned.st_dev, scanned.st_ino) == (fresh.st_dev, fresh.st_ino))
            and stat.S_ISREG(scanned.st_mode) and stat.S_ISREG(fresh.st_mode)
            and not _windows_reparse(scanned) and not _windows_reparse(fresh)
            and _windows_content_metadata(scanned) == _windows_content_metadata(fresh))


def _read_header(path: Path, expected: os.stat_result) -> _Header:
    # O_NOFOLLOW prevents a final-component symlink race when supported.
    # Compare metadata before reading, and again afterwards, so changing
    # paths/files cannot silently look like a verified stable source graph.
    flags = (os.O_RDONLY | getattr(os, "O_BINARY", 0)
             | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOFOLLOW", 0)
             | getattr(os, "O_NONBLOCK", 0))
    windows = os.name == "nt"
    fd = os.open(path, flags)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        if (not stat.S_ISREG(before.st_mode)
                or not _same_cross_metadata(before, expected, windows=windows)):
            raise OSError("source changed before header scan")
        data = stream.read(_HEADER_BYTES + 1)
        after = os.fstat(stream.fileno())
        # Keep the descriptor alive while checking the path again. Windows
        # path-path and descriptor-descriptor checks both retain raw ctime;
        # only cross-API comparisons use the comparable timestamps above.
        final = path.lstat()
        if (not _same_full_metadata(before, after, windows=windows)
                or not _same_cross_metadata(after, final, windows=windows)
                or (windows and not _same_full_metadata(expected, final, windows=True))
                or path.resolve(strict=True) != path):
            raise OSError("source changed during header scan")
    truncated = len(data) > _HEADER_BYTES
    decoder = codecs.getincrementaldecoder("utf-8")("strict")
    text = decoder.decode(data[:_HEADER_BYTES], final=not truncated)
    return _Scanner(text, truncated).parse()


def _items(value: str | Path | Iterable[str | Path]) -> Iterable[str | Path]:
    if isinstance(value, (str, Path)):
        return [value]
    if value is None:
        return []
    return value


def _scan_root(root: Path, add_issue) -> list[dict]:
    modules: list[dict] = []
    pending = [root]
    while pending:
        directory = pending.pop()
        try:
            if (directory.is_symlink()
                    or (os.name == "nt" and _windows_reparse(directory.lstat()))
                    or directory.resolve(strict=True) != directory):
                add_issue("symlink_skipped", directory, None,
                          "directory path is no longer the selected ordinary path")
                continue
            with os.scandir(directory) as iterator:
                entries = sorted(iterator, key=lambda e: e.name)
        except (OSError, RuntimeError) as exc:
            add_issue("directory_unreadable", directory, None, str(exc))
            continue
        for entry in entries:
            if entry.name in _IGNORED:
                continue
            path = directory / entry.name
            try:
                st = entry.stat(follow_symlinks=False)
            except OSError as exc:
                add_issue("path_unreadable", path, None, str(exc))
                continue
            if (stat.S_ISLNK(st.st_mode)
                    or (os.name == "nt" and _windows_reparse(st))):
                # We deliberately do not stat/open the target.
                add_issue("symlink_skipped", path, None,
                          "source-root traversal does not follow symlinks or Windows reparse points")
                continue
            if stat.S_ISDIR(st.st_mode):
                pending.append(path)
                continue
            if not path.name.endswith(".lean"):
                continue
            if not stat.S_ISREG(st.st_mode):
                add_issue("not_regular_source", path, None,
                          "a .lean path is not a regular file")
                continue
            try:
                relative = path.relative_to(root)
                name = _render_name((*relative.parts[:-1], relative.name[:-5]))
            except ValueError as exc:
                add_issue("invalid_module_path", path, None, str(exc))
                continue
            try:
                expected = st
                if os.name == "nt":
                    # DirEntry.stat omits identity on Windows. Acquire it
                    # before resolving the path; do not discard the attributes
                    # already observed by the directory scan.
                    expected = path.lstat()
                    if not _same_windows_entry_metadata(st, expected):
                        raise OSError("source changed since directory scan or file identity unavailable")
                if path.resolve(strict=True) != path:
                    raise OSError("source no longer has its ordinary path")
                header = _read_header(path, expected)
            except (OSError, RuntimeError, UnicodeError) as exc:
                add_issue("source_unreadable", path, name, str(exc))
                header = _Header(issues=[("source_unreadable",
                                          "source header was not available")])
            else:
                for code, detail in header.issues:
                    add_issue(code, path, name, detail)
            modules.append({
                "name": name,
                "path": str(path),
                "imports": sorted(header.imports,
                                  key=lambda d: (d["module"], d["modifiers"], d["line"])),
                "complete": not header.issues,
                "module_mode": header.module_mode,
                "prelude": header.prelude,
            })
    return modules


def _cycles(edges: dict[str, set[str]]) -> list[list[str]]:
    """Find exact cyclic SCCs iteratively (no recursive depth limit)."""
    visited: set[str] = set()
    finish: list[str] = []
    reverse: dict[str, set[str]] = {name: set() for name in edges}
    for source, dependencies in edges.items():
        for dep in dependencies:
            reverse[dep].add(source)
    for root in sorted(edges):
        if root in visited:
            continue
        visited.add(root)
        stack = [(root, iter(sorted(edges[root])))]
        while stack:
            node, children = stack[-1]
            child = next(children, None)
            if child is None:
                finish.append(node)
                stack.pop()
            elif child not in visited:
                visited.add(child)
                stack.append((child, iter(sorted(edges[child]))))
    visited.clear()
    cycles: list[list[str]] = []
    for root in reversed(finish):
        if root in visited:
            continue
        visited.add(root)
        component: list[str] = []
        todo = [root]
        while todo:
            node = todo.pop()
            component.append(node)
            for child in sorted(reverse[node]):
                if child not in visited:
                    visited.add(child)
                    todo.append(child)
        if len(component) > 1 or root in edges[root]:
            cycles.append(sorted(component))
    return sorted(cycles)


def _rebuild_batches(affected: set[str], edges: dict[str, set[str]]) -> list[list[str]]:
    """Group the complete affected subgraph by dependency-first readiness."""
    order = TopologicalSorter({name: edges[name] & affected for name in affected})
    order.prepare()
    batches = []
    while order.is_active():
        ready = sorted(order.get_ready())
        batches.append(ready)
        order.done(*ready)
    return batches


def plan(source_roots: str | Path | Iterable[str | Path],
         changed_modules: str | Path | Iterable[str | Path], *,
         rebuild_batches: bool = False) -> dict:
    """Return a deterministic source-only reverse-import plan.

    Source roots are module roots: A/B.lean denotes A.B. Changed inputs can
    be exact names or .lean paths relative to a source root (absolute paths
    must match a scanned file). On Windows, an explicitly selected ordinary
    source-root spelling may also match the exact scanned relative suffix.
    Changed paths containing `..` components are rejected instead of being
    lexically collapsed. A partial graph is returned even on uncertain input,
    but its status is incomplete and must not be used as a full cone.
    """
    issues: list[dict] = []

    def add_issue(code, path, module, detail):
        issues.append({
            "code": code,
            "path": str(path) if path is not None else None,
            "module": module,
            "detail": detail,
        })

    roots: set[Path] = set()
    root_aliases: dict[str, set[str]] = defaultdict(set)
    for raw in _items(source_roots):
        try:
            path = Path(raw).expanduser().absolute()
            if (path.is_symlink()
                    or (os.name == "nt" and _windows_reparse(path.lstat()))):
                add_issue("symlink_source_root", path, None,
                          "select the actual directory rather than a symlink or Windows reparse point")
                continue
            root = path.resolve(strict=True)
            if not root.is_dir():
                raise OSError("source root is not a directory")
            roots.add(root)
            # Windows short names (e.g. RUNNER~1) may survive in an absolute
            # input path even though the selected root resolves to its long
            # spelling. Admit only the explicitly selected, ordinary prefix.
            if (os.name == "nt" and path.parts != root.parts
                    and _ordinary_windows_alias_root(path, root)):
                root_aliases[str(path)].add(str(root))
        except (OSError, RuntimeError, TypeError, ValueError) as exc:
            add_issue("invalid_source_root", str(raw), None, str(exc))
    ordered_roots = sorted(roots)
    for spelling, targets in sorted(root_aliases.items()):
        if len(targets) > 1:
            add_issue("ambiguous_source_root", spelling, None,
                      "selected root spelling maps to multiple canonical directories")
    if not ordered_roots:
        add_issue("no_source_roots", None, None, "no readable source roots")
    records: list[dict] = []
    for root in ordered_roots:
        records.extend(_scan_root(root, add_issue))
    records.sort(key=lambda d: (d["name"], d["path"]))
    by_name: dict[str, set[str]] = defaultdict(set)
    by_path: dict[str, set[str]] = defaultdict(set)
    for row in records:
        by_name[row["name"]].add(row["path"])
        by_path[row["path"]].add(row["name"])
    for name, paths in sorted(by_name.items()):
        if len(paths) > 1:
            add_issue("duplicate_module", None, name,
                      "module maps to multiple sources: " + ", ".join(sorted(paths)))
    for path, names in sorted(by_path.items()):
        if len(names) > 1:
            add_issue("ambiguous_source_path", path, None,
                      "overlapping roots map source to multiple modules: "
                      + ", ".join(sorted(names)))

    changed: set[str] = set()
    requested = list(_items(changed_modules))
    if not requested:
        add_issue("no_changed_modules", None, None, "no changed inputs supplied")
    for raw in requested:
        if not isinstance(raw, (str, Path)):
            add_issue("invalid_changed_input", None, None, "expected a module or .lean path")
            continue
        value = str(raw)
        if value.endswith(".lean") or isinstance(raw, Path):
            try:
                path = Path(value).expanduser()
            except (RuntimeError, ValueError) as exc:
                add_issue("invalid_changed_input", value, None, str(exc))
                continue
            # Collapsing a parent component can invent an alias through a
            # missing directory or a symlink. Do not resolve or inspect an
            # untrusted changed path: match only ordinary scanned paths.
            if ".." in path.parts:
                add_issue("invalid_changed_path", value, None,
                          "parent directory components (..) are not supported in changed paths")
                continue
            candidates = ([(path, r) for r in ordered_roots] if path.is_absolute()
                          else [(r / path, r) for r in ordered_roots])
            matches: set[str] = set()
            found_paths: set[str] = set()
            for p, root in candidates:
                normalized = Path(os.path.abspath(p))
                if _under(normalized, root):
                    key = str(normalized)
                    if key in by_path:
                        found_paths.add(key)
                        matches.update(by_path[key])
            if path.is_absolute():
                for spelling, targets in sorted(root_aliases.items()):
                    for target in sorted(targets):
                        mapped = _selected_root_alias(path, Path(spelling), Path(target))
                        # No abspath/resolve, case folding or additional path
                        # lookup on an aliased suffix: exact scanned key only.
                        if mapped is not None and str(mapped) in by_path:
                            key = str(mapped)
                            found_paths.add(key)
                            matches.update(by_path[key])
            # An exact module name can itself end in the component "lean".
            # Never silently pick between differing module and path matches.
            named = _normalized_name(value) if isinstance(raw, str) else None
            named_match = named is not None and named in by_name
            if named_match:
                matches.add(named)
            if not matches:
                add_issue("unknown_changed_path", value, None,
                          "path or exact module not found in the explicitly scanned source roots")
            elif len(found_paths) > 1 or len(matches) > 1:
                add_issue("ambiguous_changed_path", value, None,
                          "multiple source-root or module matches: "
                          + ", ".join(sorted(matches)))
            changed.update(matches)
        else:
            name = _normalized_name(value)
            if name is None or name not in by_name:
                add_issue("unknown_changed_module", None, value,
                          "module is not a recognized module in the source roots")
            else:
                changed.add(name)

    edges: dict[str, set[str]] = {name: set() for name in by_name}
    reverse: dict[str, set[str]] = defaultdict(set)
    external: dict[str, set[str]] = defaultdict(set)
    for row in records:
        name = row["name"]
        for imp in row["imports"]:
            dep = imp["module"]
            if dep in by_name:
                edges[name].add(dep)
                reverse[dep].add(name)
            else:
                external[dep].add(name)
    for component in _cycles(edges):
        add_issue("import_cycle", None, component[0],
                  "cyclic source imports: " + ", ".join(component))
    affected = set(changed)
    todo = deque(sorted(changed))
    while todo:
        name = todo.popleft()
        for importer in sorted(reverse[name]):
            if importer not in affected:
                affected.add(importer)
                todo.append(importer)
    unresolved = [{"module": m, "importers": sorted(users)}
                  for m, users in sorted(external.items())]
    issues.sort(key=lambda d: (d["code"], d["path"] or "",
                               d["module"] or "", d["detail"]))
    complete = not issues and not unresolved
    result = {
        "schema": SCHEMA,
        "status": "complete" if complete else "incomplete",
        "result": "pass" if complete else "indeterminate",
        "complete": complete,
        "scope": {
            "kind": "explicit-source-header",
            "runtime_dependencies": "not-inspected",
            "implicit_init": "not-included",
            "implicit_init_note": "no implicit Init, runtime .olean imports, or loaded artifacts are inferred",
            "excluded_directory_names": sorted(_IGNORED),
            "symlinks": "not-followed",
            "symlink_scope": "source traversal and changed-path matching; selected root ancestors may be canonicalized",
            "changed_path_policy": "exact scanned .lean paths or module names; Windows explicitly selected ordinary root spellings may map to exact scanned suffixes; parent directory components rejected",
            "header_byte_limit": _HEADER_BYTES,
            "header_import_limit": _HEADER_IMPORT_LIMIT,
            "header_issue_limit": _HEADER_ISSUE_LIMIT,
            "body_validation": "not-performed",
            "affected_meaning": "known explicit reverse-import closure within specified source roots",
            "limitations": [
                "not Lean's complete parser or Lake's module resolver",
                "external imports or unrecognized headers prevent a complete result",
                "no guarantee against an adversarial concurrent filesystem mutation",
                "no compiled-module or semantic proof validation",
            ],
        },
        "source_roots": list(map(str, ordered_roots)),
        "modules": records,
        "changed": sorted(changed),
        "affected": sorted(affected),
        "unresolved_external": unresolved,
        "issues": issues,
        "counts": {
            "source_records": len(records),
            "unique_modules": len(by_name),
            "changed": len(changed),
            "affected": len(affected),
            "unresolved_external": len(unresolved),
            "issues": len(issues),
        },
    }
    if rebuild_batches:
        result["rebuild_batches"] = _rebuild_batches(affected, edges) if complete else None
    return result
