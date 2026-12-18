#!/usr/bin/env python3
"""Fail unless the #print axioms log covers exactly the expected roots
and every root depends only on the permitted kernel axioms.

Usage: python3 -u scripts/check_axioms.py audit.log

Produce the log from the repository root, after a build:
    lake env lean scripts/audit_simultaneous.lean > audit.log 2>&1

Checks, each reported as one line under "AXIOM CHECK FAILED":
  - a root in ROOTS is missing from the log;
  - a root is printed more than once;
  - a printed root is not in ROOTS;
  - a root depends on an axiom outside ALLOWED.
Wrapped #print output is rejoined before parsing. Success prints
"AXIOM CHECK OK". Exit status: 0 on success, 1 on any failed check,
2 on bad usage (the docstring is printed).

Sync: ROOTS must hold the same names as the #print axioms lines in
scripts/audit_simultaneous.lean. Order does not matter. Change one file
without the other and the check fails (missing or unexpected roots).
ALLOWED must match permitted_axioms in comparator.json.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

ROOTS = [
    "EvenHoleFreeGraphs.holeConclusion_of_smaller",
    "EvenHoleFreeGraphs.edgeConclusion_of_smaller",
    "EvenHoleFreeGraphs.singletonConclusion_of_smaller",
    "EvenHoleFreeGraphs.emptyConclusion_of_smaller",
    "EvenHoleFreeGraphs.cliqueConclusion_of_smaller",
    "EvenHoleFreeGraphs.simultaneous_step",
    "EvenHoleFreeGraphs.simultaneous_protection",
    "EvenHoleFreeGraphs.hole_protection_of_smaller",
    "EvenHoleFreeGraphs.exists_bisimplicial",
    "EvenHoleFreeGraphs.hole_protection_induction",
    "EvenHoleFreeGraphs.hole_protection",
    "EvenHoleFreeGraphs.clique_protection",
    "EvenHoleFreeGraphs.Boundary.clique_size_three_fails",
    "EvenHoleFreeGraphs.Boundary.chorded_cycle_protector_fails",
    "EvenHoleFreeGraphs.Boundary.squareFree_not_enough",
    "EvenHoleFreeGraphs.Boundary.squareFree_edge_protection_fails",
    "EvenHoleFreeGraphs.Boundary.odd_hole_protection_without_EHF_fails",
    "EvenHoleFreeGraphs.Boundary.dominating_hole_no_witness",
    "EvenHoleFreeGraphs.Boundary.unchanged_neighbors_not_enough",
]

LINE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$")
NONE = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")


def logical_lines(raw: list[str]) -> list[str]:
    """Join #print axioms records that Lean wrapped across physical lines.

    Long names make Lean break the axiom list, e.g.
    "'X' depends on axioms: [propext," / " Classical.choice," / " Quot.sound]".
    """
    out: list[str] = []
    buf: str | None = None
    for ln in raw:
        if buf is not None:
            buf += " " + ln.strip()
            if "]" in ln:
                out.append(buf)
                buf = None
            continue
        if ln.startswith("'") and "depends on axioms: [" in ln and "]" not in ln:
            buf = ln.rstrip()
            continue
        out.append(ln)
    if buf is not None:
        out.append(buf)
    return out


def main(path: str) -> int:
    with open(path, encoding="utf-8") as f:
        lines = logical_lines([ln.rstrip("\n") for ln in f])

    seen: dict[str, set[str]] = {}
    problems: list[str] = []
    for ln in lines:
        m = LINE.match(ln)
        if m:
            name = m.group(1)
            axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        else:
            m = NONE.match(ln)
            if not m:
                continue
            name, axioms = m.group(1), set()
        if name in seen:
            problems.append(f"{name}: printed more than once")
        seen[name] = axioms

    for root in ROOTS:
        if root not in seen:
            problems.append(f"{root}: missing from audit output")
            continue
        bad = seen[root] - ALLOWED
        if bad:
            problems.append(f"{root}: non-standard axioms {sorted(bad)}")

    extra = set(seen) - set(ROOTS)
    if extra:
        problems.append(f"unexpected roots printed: {sorted(extra)}")

    if problems:
        print("AXIOM CHECK FAILED")
        for p in problems:
            print("  " + p)
        return 1

    print(f"AXIOM CHECK OK: {len(ROOTS)} roots, axioms within {sorted(ALLOWED)}")
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
