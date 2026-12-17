#!/usr/bin/env python3
"""Check that this repository contains exactly what it says it contains.

The axiom audit (`scripts/audit_axioms.py`) asks Lean what every declaration
depends on. This script inspects the source tree without needing a build:

  * the set of files is exactly the expected set: the modules listed in
    `audit/manifest.json`, the library root, the audit file, the benchmark
    protocol files, and the fixed project files;
  * the roots in `lakefile.lean` are exactly those modules plus the root and
    audit files, with no foreign roots or wildcards;
  * the imports in `RecognitionPhysics.lean` are exactly those modules;
  * every `import` names Mathlib, Lean, or a listed module;
  * no Lean code contains an unfinished proof (`sorry`, `sorryAx`, `admit`),
    a compiler-trusting `native_decide` proof, an `axiom` declaration, or a
    `*_hypothesis` stub;
  * no file contains a machine-local path, a network address, a mail address,
    a link outside the approved host/path list, or an em dash.

Maintainers can pass `--deny-file FILE` with extra patterns, one Python regular
expression per line, matched case-insensitively against every file.

Run `--selftest` to verify that every check rejects planted violations.

Usage:
    python3 scripts/airlock_lint.py
    python3 scripts/airlock_lint.py --selftest
    python3 scripts/airlock_lint.py --deny-file FILE
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "audit" / "manifest.json"

PROJECT_FILES = {
    ".gitignore",
    "LICENSE",
    "README.md",
    "RecognitionPhysics.lean",
    "RecognitionPhysics/Audit.lean",
    "audit/manifest.json",
    "benchmarks/README.md",
    "benchmarks/verify_commitment.py",
    "lake-manifest.json",
    "lakefile.lean",
    "lean-toolchain",
    "scripts/airlock_lint.py",
    "scripts/audit_axioms.py",
}
SKIP_DIRS = {".git", ".lake", "__pycache__"}
IGNORED_FILES = {"VERIFY_RECEIPT.md"}

# Exact (hostname, optional_path_prefix) rules. Path prefixes match either
# exact equality or a path-segment boundary (`prefix + "/"`).
ALLOWED_URL_RULES: list[tuple[str, str | None]] = [
    ("github.com", "/leanprover-community"),
    ("github.com", "/leanprover"),
    ("github.com", "/jonwashburn/moral-code"),
    ("github.com", "/jonwashburn/recognition-physics"),
    ("lean-lang.org", None),
    ("leanprover-community.github.io", None),
    ("www.apache.org", None),
    ("recognitionphysics.org", None),
    ("distinction.one", "/ni"),
]

SLASH = "/"
TEXT_RULES = [
    ("machine-local path", re.compile(SLASH + r"(Users|home|private|tmp|var|mnt|root)" + SLASH)),
    ("home-relative path", re.compile(r"(?<![\w.])~" + SLASH)),
    ("network address", re.compile(r"(?<![\d.])(?:\d{1,3}\.){3}\d{1,3}(?![\d.])")),
    ("mail address", re.compile(r"[\w.+-]+@[\w-]+\.[\w.-]+")),
    ("em dash", re.compile(chr(0x2014))),
]
URL = re.compile(r"https?:" + SLASH + SLASH + r"[^\s\"'<>)\]]+", re.I)

CODE_RULES = [
    ("unfinished proof", re.compile(r"(?<![A-Za-z0-9_'.])(sorry|admit)(?![A-Za-z0-9_'])|(?<![A-Za-z0-9_'])sorryAx(?![A-Za-z0-9_'])")),
    ("compiler-trusting proof", re.compile(r"(?<![A-Za-z0-9_'.])native_decide(?![A-Za-z0-9_'])")),
    ("axiom declaration", re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+)*axiom\s")),
    ("hypothesis stub", re.compile(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
        r"(?:theorem|lemma|def|abbrev|structure|class|instance|opaque)\s+[\w.']*_hypothesis\b")),
]
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+((?:[\w.]+|«[^»]+»)+)")
ROOTS_ASSIGN = re.compile(r"\broots\s*:=\s*(.*?)(?=\n\S|\Z)", re.S)


def url_allowed(raw_url: str) -> bool:
    """Validate URL against exact hostname and path-segment prefix rules."""
    # Reject path-traversal segments BEFORE stripping trailing punctuation so
    # URLs ending in `/..` cannot evade traversal checks.
    raw_lower = raw_url.lower()
    if "/.." in raw_lower or "%2e" in raw_lower or "\\" in raw_url:
        return False
    cleaned = raw_url.rstrip(".,;:")
    parsed = urlparse(cleaned)
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
        return False
    host = parsed.netloc.lower()
    path = parsed.path or "/"
    if ".." in path.split("/"):
        return False
    for allowed_host, prefix in ALLOWED_URL_RULES:
        if host != allowed_host:
            continue
        if prefix is None:
            return True
        if path == prefix or path.startswith(prefix + "/"):
            return True
    return False


def split_lean(src: str) -> str:
    """Return the code of a Lean file with every comment removed."""
    code: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        if depth == 0:
            if two == "/-":
                depth = 1
                i += 2
                continue
            if two == "--":
                j = src.find("\n", i)
                i = n if j == -1 else j
                continue
            if src[i] == '"':
                j = i + 1
                while j < n and src[j] != '"':
                    if src[j] == "\\":
                        j += 1
                    j += 1
                code.append('""' + "\n" * src[i:j + 1].count("\n"))
                i = j + 1
                continue
            code.append(src[i])
            i += 1
        else:
            if two == "/-":
                depth += 1
                i += 2
                continue
            if two == "-/":
                depth -= 1
                if depth == 0:
                    code.append(" ")
                i += 2
                continue
            if src[i] == "\n":
                code.append("\n")
            i += 1
    return "".join(code)


def line_of(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def repo_files() -> list[str]:
    found: list[str] = []
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if rel.as_posix() in IGNORED_FILES or rel.suffix == ".pyc":
            continue
        found.append(rel.as_posix())
    return found


def check_text(rel: str, text: str, deny: list[re.Pattern]) -> list[str]:
    out: list[str] = []
    for label, pattern in TEXT_RULES:
        for m in pattern.finditer(text):
            out.append(f"{rel}:{line_of(text, m.start())}: {label}")
    for m in URL.finditer(text):
        if not url_allowed(m.group(0)):
            out.append(f"{rel}:{line_of(text, m.start())}: link to a host that is not on the list: {m.group(0)}")
    for pattern in deny:
        for m in pattern.finditer(text):
            out.append(f"{rel}:{line_of(text, m.start())}: denied pattern #{deny.index(pattern) + 1}")
    return out


def check_code(rel: str, text: str, allowed_imports: set[str]) -> list[str]:
    out: list[str] = []
    code = split_lean(text)
    for label, pattern in CODE_RULES:
        for m in pattern.finditer(code):
            out.append(f"{rel}:{line_of(code, m.start())}: {label}")
    for m in IMPORT.finditer(code):
        name = m.group(1)
        top = name.split(".")[0]
        if top in ("Mathlib", "Lean", "Std", "Batteries", "Init"):
            continue
        if rel == "lakefile.lean" and name == "Lake":
            continue
        if name not in allowed_imports:
            out.append(f"{rel}:{line_of(code, m.start())}: import of a module that is not listed: {name}")
    return out


def lakefile_roots(text: str) -> tuple[set[str], list[str]]:
    """Extract all roots from `roots := #[ ... ]` in lakefile.lean.

    Rejects wildcard globs, appended root arrays (`++`), multiple root blocks,
    or any root expression other than a single literal `#[]` array of names.
    """
    code = split_lean(text)
    errs: list[str] = []
    if re.search(r"\bglobs\s*:=", code):
        errs.append("lakefile.lean: uses wildcard globs instead of explicit roots")
    assigns = ROOTS_ASSIGN.findall(code)
    if len(assigns) != 1:
        errs.append(f"lakefile.lean: expected exactly 1 roots assignment, found {len(assigns)}")
        return set(), errs
    expr = assigns[0].strip()
    m_arr = re.fullmatch(r"#\[(.*)\]", expr, re.S)
    if not m_arr:
        errs.append("lakefile.lean: roots must be a single literal #[...] array with no appended expressions")
        return set(), errs
    raw_items = [item.strip() for item in m_arr.group(1).split(",") if item.strip()]
    roots: set[str] = set()
    for item in raw_items:
        m = re.fullmatch(r"`([A-Za-z_][\w.]*)", item)
        if not m:
            errs.append(f"lakefile.lean: unexpected root entry: {item}")
            continue
        name = m.group(1)
        if name in roots:
            errs.append(f"lakefile.lean: duplicate root: {name}")
        roots.add(name)
    return roots, errs


def run(deny: list[re.Pattern]) -> list[str]:
    failures: list[str] = []
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    modules: list[str] = manifest["modules"]
    module_files = {m.replace(".", "/") + ".lean" for m in modules}
    expected = module_files | PROJECT_FILES

    present = set(repo_files())
    for rel in sorted(present - expected):
        failures.append(f"{rel}: file is not on the list")
    for rel in sorted(expected - present):
        failures.append(f"{rel}: listed file is missing")

    if len(modules) != manifest["library"]["modules"] or len(set(modules)) != len(modules):
        failures.append("audit/manifest.json: module list and module count disagree")

    wanted_roots = set(modules) | {"RecognitionPhysics", "RecognitionPhysics.Audit"}
    roots, root_errs = lakefile_roots((ROOT / "lakefile.lean").read_text(encoding="utf-8"))
    failures += root_errs
    for name in sorted(roots - wanted_roots):
        failures.append(f"lakefile.lean: root that is not a listed module: {name}")
    for name in sorted(wanted_roots - roots):
        failures.append(f"lakefile.lean: listed module is not a root: {name}")

    root_imports = set(IMPORT.findall(split_lean((ROOT / "RecognitionPhysics.lean").read_text(encoding="utf-8"))))
    if root_imports != set(modules):
        failures.append("RecognitionPhysics.lean: imports differ from the manifest module list")

    allowed_imports = set(modules) | {"RecognitionPhysics"}
    for rel in sorted(present):
        text = (ROOT / rel).read_text(encoding="utf-8")
        failures += check_text(rel, text, deny)
        if rel.endswith(".lean"):
            failures += check_code(rel, text, allowed_imports)
    return failures


def selftest() -> int:
    """Each planted violation must be reported, and clean prose must not be."""
    w = "so" + "rry"
    planted_code = [
        ("an unfinished proof", f"theorem t : True := by {w}\n", "unfinished proof"),
        ("a direct sorryAx reference", f"theorem t : True := {w}Ax True false\n", "unfinished proof"),
        ("a qualified _root_.sorryAx reference", f"theorem t : True := _root_.{w}Ax True false\n", "unfinished proof"),
        ("a compiler-trusting proof", "theorem t : 1 = 1 := by native" + "_decide\n", "compiler-trusting proof"),
        ("an axiom declaration", "ax" + "iom choice_like : True\n", "axiom declaration"),
        ("a block-comment-split private axiom", "private/- note -/ax" + "iom split_ax : True\n", "axiom declaration"),
        ("a hypothesis stub", "def continuity" + "_hypothesis : Prop := True\n", "hypothesis stub"),
        ("an import outside the list", "import Somewhere.Else\n", "import of a module"),
        ("a modified import outside the list", "private import all Somewhere.Else\n", "import of a module"),
        ("a quoted foreign import", "import «Somewhere»\n", "import of a module"),
    ]
    planted_text = [
        ("a machine-local path", "see " + SLASH + "Users" + SLASH + "someone" + SLASH + "notes\n", "machine-local path"),
        ("a network address", "host 10" + ".0.0.7\n", "network address"),
        ("a mail address", "write to someone" + "@" + "example.org\n", "mail address"),
        ("an em dash", "one" + chr(0x2014) + "two\n", "em dash"),
        ("a link off the list", "http" + "s:" + SLASH + SLASH + "example.org/page\n", "link to a host"),
        ("a prefix-spoofed hostname", "http" + "s:" + SLASH + SLASH + "www.apache.org.evil.example/license\n", "link to a host"),
        ("an uppercase-scheme spoofed hostname", "HTTP" + "S:" + SLASH + SLASH + "www.apache.org.evil.example/license\n", "link to a host"),
        ("a prefix-spoofed path", "http" + "s:" + SLASH + SLASH + "github.com/leanprover-evil/repo\n", "link to a host"),
        ("a path-traversal URL escape", "http" + "s:" + SLASH + SLASH + "distinction.one/ni/../secret\n", "link to a host"),
        ("a trailing-dotdot URL escape", "http" + "s:" + SLASH + SLASH + "distinction.one/ni/..\n", "link to a host"),
    ]
    print("Self-test: each case below must be REJECTED.\n")
    missed = 0
    for description, source, label in planted_code:
        hit = any(label in f for f in check_code("probe.lean", source, set()))
        print(f"  {description:<52} {'rejected' if hit else 'MISSED'}")
        missed += not hit
    for description, source, label in planted_text:
        hit = any(label in f for f in check_text("probe.txt", source, []))
        print(f"  {description:<52} {'rejected' if hit else 'MISSED'}")
        missed += not hit

    foreign_roots, _ = lakefile_roots("lean_lib X where\n  roots := #[\n    `RecognitionPhysics,\n    `ForeignLib\n  ]\n")
    hit = "ForeignLib" in foreign_roots
    print(f"  {'a foreign root in lakefile.lean':<52} {'rejected' if hit else 'MISSED'}")
    missed += not hit

    _, appended_errs = lakefile_roots("lean_lib X where\n  roots := #[`RecognitionPhysics] ++ #[`ForeignLib]\n")
    hit = bool(appended_errs)
    print(f"  {'appended foreign roots in lakefile.lean':<52} {'rejected' if hit else 'MISSED'}")
    missed += not hit

    deny = [re.compile("forbidden-word", re.I)]
    hit = bool(check_text("probe.txt", "a Forbidden-Word here\n", deny))
    print(f"  {'a pattern from a deny file':<52} {'rejected' if hit else 'MISSED'}")
    missed += not hit

    prose = f"/- This comment says {w} and ax" + "iom Foo, neither of which is code. -/\ntheorem t : True := trivial\n"
    clean = not check_code("probe.lean", prose, set())
    print(f"  {'prose about unfinished proofs is not code':<52} {'clean' if clean else 'FALSE POSITIVE'}")
    missed += not clean

    print()
    if missed:
        print(f"{missed} case(s) wrong. The lint does not discriminate.")
        return 1
    print("The lint discriminates: every planted violation was rejected.")
    return 0


def main(argv: list[str]) -> int:
    if "--selftest" in argv:
        return selftest()
    deny: list[re.Pattern] = []
    if "--deny-file" in argv:
        path = Path(argv[argv.index("--deny-file") + 1])
        for line in path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                deny.append(re.compile(line, re.I))
    failures = run(deny)
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    print(f"files checked: {len(repo_files())} ({len(manifest['modules'])} library modules)")
    if deny:
        print(f"extra denied patterns: {len(deny)}")
    if failures:
        print(f"\nFAIL: {len(failures)} violation(s)\n")
        for f in failures:
            print(f"  {f}")
        return 1
    print("\nPASS: 0 violations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
