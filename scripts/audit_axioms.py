#!/usr/bin/env python3
"""Check the library's axiom claims against what Lean actually reports.

Every constant declared in this library must rest only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
zero `sorryAx`, and zero compiler-trusting `native_decide` proofs.

This script elaborates `RecognitionPhysics/Audit.lean` and compares what Lean
prints against `audit/manifest.json`:

  * the every-declaration audit ran exactly once, covered the exact number of
    modules and constants recorded in the manifest, and found zero constants
    outside the allowed axioms;
  * every headline declaration appears once with the exact axiom basis listed
    in the manifest (no duplicate or missing entries);
  * every manifest declaration was printed (so a rename or deletion fails);
  * the source (including the root `RecognitionPhysics.lean`) declares no
    `axiom` and contains no unfinished proof.

Run `--selftest` to verify that the gate rejects known-wrong perturbations.

Usage:
    python3 scripts/audit_axioms.py            # elaborate and check
    python3 scripts/audit_axioms.py --selftest # check that the gate discriminates
"""

from __future__ import annotations

import copy
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "RecognitionPhysics"
ROOT_MODULE = ROOT / "RecognitionPhysics.lean"
AUDIT_FILE = LIB / "Audit.lean"
MANIFEST = ROOT / "audit" / "manifest.json"

DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[(.*)$")
NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")
SUMMARY = re.compile(r"every-declaration audit: (.*)$")


def all_lean_sources() -> list[Path]:
    """Every library Lean source file, including the root module."""
    paths = [ROOT_MODULE] if ROOT_MODULE.is_file() else []
    paths.extend(sorted(LIB.rglob("*.lean")))
    return paths


def elaborate() -> str:
    """Elaborate the audit file and return its output."""
    proc = subprocess.run(
        ["lake", "env", "lean", str(AUDIT_FILE.relative_to(ROOT))],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        print(out, file=sys.stderr)
        raise SystemExit(f"audit file failed to elaborate (exit {proc.returncode})")
    return out


def parse(output: str) -> tuple[dict[str, list[str]], dict[str, int] | None, list[str]]:
    """Parse printed axiom bases and the every-declaration summary line.

    Rejects duplicate summaries or duplicate declaration prints rather than
    silently overwriting earlier entries.
    """
    observed: dict[str, list[str]] = {}
    summary: dict[str, int] | None = None
    errors: list[str] = []
    pending_name: str | None = None
    pending_axioms: list[str] = []

    def record(name: str, axioms: list[str]) -> None:
        if name in observed:
            errors.append(f"duplicate axiom report in Audit.lean output: {name}")
        else:
            observed[name] = sorted(axioms)

    def flush() -> None:
        nonlocal pending_name, pending_axioms
        if pending_name is not None:
            record(pending_name, pending_axioms)
        pending_name, pending_axioms = None, []

    for line in output.splitlines():
        m = SUMMARY.search(line)
        if m:
            flush()
            if summary is not None:
                errors.append("duplicate every-declaration audit summary in output")
            parsed: dict[str, int] = {}
            for field in m.group(1).split():
                key, _, value = field.partition("=")
                parsed[key] = int(value)
            summary = parsed
            continue
        m = NO_AXIOMS.search(line)
        if m:
            flush()
            record(m.group(1), [])
            continue
        m = DEPENDS.search(line)
        if m:
            flush()
            pending_name = m.group(1)
            rest = m.group(2)
            done = rest.endswith("]")
            pending_axioms = [a.strip() for a in rest.rstrip("]").split(",") if a.strip()]
            if done:
                flush()
            continue
        if pending_name is not None:
            done = line.rstrip().endswith("]")
            pending_axioms += [
                a.strip() for a in line.rstrip().rstrip("]").split(",") if a.strip()
            ]
            if done:
                flush()
    flush()
    return observed, summary, errors


def strip_comments_and_strings(src: str) -> str:
    """Return Lean source with block comments, line comments, and string
    literals stripped while preserving line numbers."""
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


def code_lines(path: Path):
    """Yield (line number, code) for every line after stripping comments."""
    stripped = strip_comments_and_strings(path.read_text(encoding="utf-8"))
    for number, line in enumerate(stripped.splitlines(), start=1):
        yield number, line


AXIOM_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\s+([^\s{(:]+)"
)


def declared_axioms() -> list[str]:
    """Every `axiom` declared in the library source, with its namespace."""
    found: list[str] = []
    for path in all_lean_sources():
        namespace: list[str] = []
        for _, code in code_lines(path):
            s = code.strip()
            if s.startswith("namespace "):
                namespace.append(s[len("namespace "):].strip())
            elif s.startswith("end ") and namespace and s[len("end "):].strip() == namespace[-1]:
                namespace.pop()
            else:
                m = AXIOM_DECL.match(s)
                if m:
                    found.append(".".join(namespace + [m.group(1)]))
    return found


UNFINISHED = re.compile(
    r"(?<![A-Za-z0-9_'.])(sorry|admit|native_decide)(?![A-Za-z0-9_'])"
    r"|(?<![A-Za-z0-9_'])sorryAx(?![A-Za-z0-9_'])"
)


def unfinished_proofs() -> list[str]:
    """Every incomplete proof in the library source, by file and line."""
    hits: list[str] = []
    for path in all_lean_sources():
        for number, code in code_lines(path):
            m = UNFINISHED.search(code)
            if m:
                hits.append(f"{path.relative_to(ROOT)}:{number}: {m.group(0)}")
    return hits


def check(
    observed: dict[str, list[str]],
    summary: dict[str, int] | None,
    manifest: dict,
    parse_errors: list[str] | None = None,
) -> list[str]:
    failures: list[str] = list(parse_errors or [])
    allowed = set(manifest["allowed_axioms"])

    if summary is None:
        failures.append("the every-declaration audit printed no summary: it did not run")
    else:
        library = manifest["library"]
        if summary.get("outside_allowed") != 0:
            failures.append(
                f"{summary.get('outside_allowed')} constant(s) depend on an axiom outside {sorted(allowed)}"
            )
        for key in ("modules", "constants", "theorems", "union_axioms"):
            if summary.get(key) != library[key]:
                failures.append(
                    f"every-declaration audit covered {summary.get(key)} {key}; manifest records {library[key]}"
                )

    for name, axioms in sorted(observed.items()):
        outside = sorted(set(axioms) - allowed)
        if outside:
            failures.append(f"{name} depends on {', '.join(outside)}")

    claimed: dict[str, list[str]] = {}
    for entry in manifest["declarations"]:
        name = entry["name"]
        if name in claimed:
            failures.append(f"duplicate declaration entry in audit/manifest.json: {name}")
        else:
            claimed[name] = sorted(entry["axioms"])

    for name, expected in sorted(claimed.items()):
        if name not in observed:
            failures.append(
                f"{name} is in the manifest but was not printed: renamed, deleted, "
                "or missing from RecognitionPhysics/Audit.lean"
            )
            continue
        actual = observed[name]
        if actual != expected:
            gained = sorted(set(actual) - set(expected))
            shed = sorted(set(expected) - set(actual))
            detail = []
            if gained:
                detail.append("gained " + ", ".join(gained))
            if shed:
                detail.append("shed " + ", ".join(shed))
            failures.append(f"{name} {'; '.join(detail)} (manifest says {expected})")

    for name in sorted(set(observed) - set(claimed)):
        failures.append(f"{name} is printed by the audit file but has no manifest entry")

    permitted = {a["name"] for a in manifest["project_axioms_allowed"]}
    for name in declared_axioms():
        if name not in permitted:
            failures.append(f"project axiom declared in source: {name}")

    for hit in unfinished_proofs():
        failures.append(f"unfinished proof: {hit}")

    return failures


def selftest(
    observed: dict[str, list[str]],
    summary: dict[str, int] | None,
    manifest: dict,
    parse_errors: list[str],
) -> int:
    """The gate must pass on the clean baseline and reject known-wrong data."""
    baseline = check(observed, summary, manifest, parse_errors)
    if baseline:
        print("Baseline audit is NOT clean; refusing to certify self-test:", file=sys.stderr)
        for f in baseline:
            print(f"  {f}", file=sys.stderr)
        return 1

    cases: list[tuple[str, dict[str, list[str]], dict[str, int] | None, dict, list[str]]] = []
    victim = sorted(observed)[0]

    perturbed = copy.deepcopy(observed)
    perturbed[victim] = sorted(perturbed[victim] + ["CustomProjectAxiom"])
    cases.append(("a headline theorem silently acquires a custom axiom", perturbed, summary, manifest, []))

    perturbed = copy.deepcopy(observed)
    perturbed.pop(victim)
    cases.append(("a headline theorem is deleted or renamed", perturbed, summary, manifest, []))

    perturbed = copy.deepcopy(observed)
    perturbed[victim] = sorted(perturbed[victim] + ["sorryAx"])
    cases.append(("a headline theorem is closed with sorry", perturbed, summary, manifest, []))

    with_axioms = [n for n in sorted(observed) if observed[n]]
    if with_axioms:
        perturbed = copy.deepcopy(observed)
        perturbed[with_axioms[0]] = perturbed[with_axioms[0]][1:]
        cases.append(("a headline theorem sheds an axiom unrecorded", perturbed, summary, manifest, []))

    if summary is not None:
        bad = dict(summary)
        bad["outside_allowed"] = 1
        cases.append(("one constant in the library leaves the allowed axioms", observed, bad, manifest, []))

        bad = dict(summary)
        bad["constants"] = bad["constants"] - 1
        cases.append(("the every-declaration audit covers one constant fewer", observed, bad, manifest, []))

    cases.append(("the every-declaration audit does not run", observed, None, manifest, []))

    dup_manifest = copy.deepcopy(manifest)
    dup_manifest["declarations"].append(copy.deepcopy(dup_manifest["declarations"][0]))
    cases.append(("duplicate declaration entry in manifest", observed, summary, dup_manifest, []))

    _, _, dup_errs = parse(f"'{victim}' depends on axioms: [propext]\n'{victim}' depends on axioms: [propext]\n")
    cases.append(("duplicate axiom report in Lean output", observed, summary, manifest, dup_errs))

    print("Self-test: each case below must be REJECTED.\n")
    wrongly_passed = 0
    for description, data, summ, man, errs in cases:
        failures = check(data, summ, man, errs)
        verdict = "rejected" if failures else "ACCEPTED (gate is broken)"
        if not failures:
            wrongly_passed += 1
        print(f"  {description:<62} {verdict}")

    wrongly_passed += source_scanner_selftest()

    print()
    if wrongly_passed:
        print(f"{wrongly_passed} known-wrong case(s) passed. The gate does not discriminate.")
        return 1
    print("The gate discriminates: every known-wrong case was rejected.")
    return 0


def source_scanner_selftest() -> int:
    """The source scanners must find a planted defect and ignore a discussed one."""
    planted = (
        "/- A docstring that says sorry and axiom Foo, neither of which is real. -/\n"
        "namespace AuditSelftest\n"
        "theorem planted : True := by sorry\n"
        "/- inline comment -/ theorem plantedQual : True := _root_.sorryAx True false\n"
        "private/- note -/axiom plantedAxiom : True\n"
        "end AuditSelftest\n"
    )
    failures = 0
    probe_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            dir=LIB,
            prefix="_audit_selftest_probe_",
            suffix=".lean",
            delete=False,
        ) as handle:
            handle.write(planted)
            probe_path = Path(handle.name)
        hits = [h for h in unfinished_proofs() if probe_path.name in h]
        found_sorry = any(":3: sorry" in h for h in hits)
        found_qual = any(":4: sorryAx" in h for h in hits)
        found_axiom = "AuditSelftest.plantedAxiom" in declared_axioms()
        print(f"  {'a planted sorry is found in the source':<62} "
              f"{'rejected' if found_sorry else 'MISSED (scanner is blind)'}")
        print(f"  {'a commented _root_.sorryAx is found in the source':<62} "
              f"{'rejected' if found_qual else 'MISSED (scanner is blind)'}")
        print(f"  {'a commented private axiom is found in the source':<62} "
              f"{'rejected' if found_axiom else 'MISSED (scanner is blind)'}")
        failures += (not found_sorry) + (not found_qual) + (not found_axiom)
    finally:
        if probe_path is not None:
            probe_path.unlink(missing_ok=True)

    clean = not unfinished_proofs() and not declared_axioms()
    print(f"  {'prose discussing sorry or axioms does not register':<62} "
          f"{'clean' if clean else 'FALSE POSITIVE (scanner reads prose)'}")
    return failures + (0 if clean else 1)


def main(argv: list[str]) -> int:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    observed, summary, parse_errors = parse(elaborate())

    if "--selftest" in argv:
        return selftest(observed, summary, manifest, parse_errors)

    failures = check(observed, summary, manifest, parse_errors)

    if summary is not None:
        print(
            f"every declaration: {summary['constants']} constants in {summary['modules']} modules "
            f"({summary['theorems']} of them theorems)"
        )
        print(f"  {summary['union_axioms']} distinct standard axiom(s) reached across the whole library")
        print(f"  {summary['outside_allowed']} axiom(s) outside {{propext, Classical.choice, Quot.sound}}")
    print(f"headline declarations: {len(observed)} printed by {AUDIT_FILE.name}")
    print(f"  {sum(1 for a in observed.values() if not a)} depend on no axioms at all")
    print(f"  {sum(1 for a in observed.values() if 'Classical.choice' in a)} carry Classical.choice")
    print(f"{len(declared_axioms())} project axiom(s) declared in source")
    print(f"{len(unfinished_proofs())} unfinished proof(s) in source")

    if failures:
        print(f"\nFAIL: {len(failures)} discrepancy(ies) between claim and fact\n")
        for f in failures:
            print(f"  {f}")
        return 1

    print("\nPASS: every claim in audit/manifest.json matches what Lean reports.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
