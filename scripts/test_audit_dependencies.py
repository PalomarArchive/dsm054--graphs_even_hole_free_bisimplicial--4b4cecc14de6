"""Synthetic tests for the dependency audit, requiring no Lean installation."""

from pathlib import Path

import pytest

from audit_dependencies import (
    DEFAULT_ROOTS, closure, default_roots, parse_export, report, verify_shared_certificates,
)


@pytest.fixture
def raw() -> str:
    """A tiny graph with a structural cycle and two overlapping branches."""
    rows = [
        ("MODULE", "EvenHoleFreeGraphs.Test"),
        ("DECL", "A", "EvenHoleFreeGraphs.Test", "theorem"),
        ("DECL", "B", "EvenHoleFreeGraphs.Test", "theorem"),
        ("DECL", "C", "EvenHoleFreeGraphs.Test", "inductive"),
        ("DECL", "D", "EvenHoleFreeGraphs.Test", "constructor"),
        ("DECL", "unused", "EvenHoleFreeGraphs.Test", "theorem"),
        ("EDGE", "A", "C", "value"),
        ("EDGE", "B", "C", "type"),
        ("EDGE", "C", "D", "structural"),
        ("EDGE", "D", "C", "type"),
        ("ROOT", "A"),
        ("ROOT", "B"),
        ("AXIOM", "A", "Classical.choice"),
        ("AXIOM", "B", "sorryAx"),
        ("DONE",),
    ]
    return "\n".join("\t".join(("AUDIT", *row)) for row in rows)


def test_closure_and_report(raw: str) -> None:
    data = parse_export(raw)
    assert closure(data["edges"], ["A", "B"]) == {"A", "B", "C", "D"}
    result = report(data, {"hole": "A", "edge": "B"})
    assert result["total"]["declarations"] == 5
    assert result["union"]["declarations"] == 4
    assert result["outside_root_union_names"] == ["unused"]
    assert result["branch_overlap"]["shared_by_all"]["declarations"] == 2
    assert result["branch_overlap"]["exclusive"]["hole"]["theorems"] == 1
    assert result["root_results"]["edge"]["nonstandard_axioms"] == ["sorryAx"]
    assert result["root_results"]["hole"]["nonstandard_axioms"] == []
    assert result["inventory"]["C"]["roots"] == ["edge", "hole"]


@pytest.mark.parametrize(
    "descr,extra,match",
    [
        ("dangling local edge", "AUDIT\tEDGE\tA\tunknown\tvalue", "Dangling local names"),
        ("missing kernel constant", "AUDIT\tMISSING\tA\tunknown", "Missing kernel constants"),
        ("duplicate declaration", "AUDIT\tDECL\tA\tEvenHoleFreeGraphs.Test\ttheorem", "Duplicate declaration"),
        ("bad edge kind", "AUDIT\tEDGE\tA\tB\twrong", "Unknown relation"),
        ("duplicate completion", "AUDIT\tDONE", "Incomplete or empty"),
    ],
)
def test_bad_export(raw: str, descr: str, extra: str, match: str) -> None:
    with pytest.raises(ValueError, match=match):
        parse_export(raw + "\n" + extra)


def test_truncated_export(raw: str) -> None:
    with pytest.raises(ValueError, match="Incomplete or empty"):
        parse_export(raw.removesuffix("AUDIT\tDONE"))


def test_wrong_roots(raw: str) -> None:
    with pytest.raises(ValueError, match="exactly the requested roots"):
        report(parse_export(raw), {"assembly": "A"})


def test_proof_body_guard(raw: str) -> None:
    with pytest.raises(ValueError, match="Expected proof-body edges absent"):
        verify_shared_certificates(parse_export(raw))


@pytest.mark.parametrize("descr, label, declaration", [
    ("unconditional hole assertion", "hole_protection", "hole_protection"),
    ("unconditional clique assertion", "clique_protection", "clique_protection"),
])
def test_public_protection_roots(descr: str, label: str, declaration: str) -> None:
    assert DEFAULT_ROOTS[label] == declaration


def test_boundary_roots(tmp_path: Path) -> None:
    """Only statement-annotated Boundary declarations augment the default roots."""
    root = tmp_path / "EvenHoleFreeGraphs"
    boundary = root / "Boundary"
    boundary.mkdir(parents=True)
    (boundary / "Example.lean").write_text(
        "namespace EvenHoleFreeGraphs.Boundary\n"
        "/-- Manuscript statement: `ex:one`. -/\ntheorem a : True := trivial\n"
        "/-- Manuscript proof: `ex:one`. -/\ntheorem b : True := trivial\n"
        "end EvenHoleFreeGraphs.Boundary\n"
    )
    (root / "Other.lean").write_text(
        "namespace EvenHoleFreeGraphs\n"
        "/-- Manuscript statement: `lem:other`. -/\ntheorem c : True := trivial\n"
        "end EvenHoleFreeGraphs\n"
    )
    assert default_roots(tmp_path) == DEFAULT_ROOTS | {
        "boundary:a": "EvenHoleFreeGraphs.Boundary.a"
    }
