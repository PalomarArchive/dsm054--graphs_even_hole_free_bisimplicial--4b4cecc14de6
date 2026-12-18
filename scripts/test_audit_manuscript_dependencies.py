"""Synthetic kernel-path projection tests; no Lean installation required."""

import pytest

from audit_manuscript import Annotation
from audit_manuscript_dependencies import project, relevant_status, render_markdown


def fixture(labels, tags, edges, inactive=()):
    """Build a small inventory and annotations with explicit edge kinds."""
    names = {name for _, _, name in tags} | {n for a, b, _ in edges for n in (a, b)}
    data = {
        "inventory": {n: {"module": "EvenHoleFreeGraphs.Test", "roots": [] if n in inactive else ["main"]} for n in names},
        "local_edges": edges,
        "root_results": {"main": {}},
    }
    annotations = [Annotation(label, role, name, "EvenHoleFreeGraphs/Test.lean") for label, role, name in tags]
    return project(dict.fromkeys(labels, "paper/test.tex"), annotations, data)


@pytest.mark.parametrize("descr, relation, expected", [
    ("proof body", "value", "review-forward"),
    ("type only", "type", "ambiguous-forward"),
    ("structural only", "structural", "ambiguous-forward"),
])
def test_forward_evidence(descr, relation, expected):
    result = fixture(["lem:a", "lem:b"], [("lem:a", "statement", "a"), ("lem:b", "statement", "b")],
                     [("a", "helper", relation), ("helper", "b", "value")])
    edge, = result["edges"]
    assert edge["status"] == expected
    witness, = edge["witnesses"].values()
    assert witness["path"] == [["a", "helper", relation], ["helper", "b", "value"]]
    assert expected in render_markdown(result)


def test_shared_boundary_and_exact_paths():
    """A shared label must not manufacture a path between unrelated declarations."""
    result = fixture(["lem:a", "lem:b", "lem:c"], [
        ("lem:a", "statement", "a"), ("lem:b", "statement", "b1"),
        ("lem:b", "statement", "b2"), ("lem:c", "statement", "b1"),
        ("lem:c", "statement", "c"),
    ], [("a", "b1", "value"), ("b2", "c", "value")])
    edges = {(e["source"], e["target"]): e for e in result["edges"]}
    assert edges["lem:a", "lem:b"]["status"] == "ambiguous-forward"
    assert "value-shared" in edges["lem:a", "lem:c"]["witnesses"]
    assert "value-exclusive" not in edges["lem:a", "lem:c"]["witnesses"]
    assert edges["lem:b", "lem:c"]["witnesses"]["value-exclusive"]["path"] == [["b2", "c", "value"]]


def test_internal_boundaries_and_cycles():
    result = fixture(["lem:a", "lem:b", "lem:c"], [
        ("lem:a", "statement", "a"), ("lem:a", "statement", "a2"),
        ("lem:b", "statement", "b"), ("lem:c", "statement", "c"),
        ("lem:a", "proof", "h"), ("lem:a", "proof", "unused"),
    ], [("a", "a2", "value"), ("a2", "h", "value"), ("h", "a2", "structural"),
        ("h", "b", "value"), ("b", "c", "value")], inactive=["unused"])
    assert {(e["source"], e["target"]) for e in result["edges"]} == {("lem:a", "lem:b"), ("lem:b", "lem:c")}
    assert result["unreachable_proof_annotations"] == [{"label": "lem:a", "name": "unused"}]
    assert result["outside_root_union"] == ["unused"]


def test_assembly_and_parallel_edges():
    result = fixture(["thm:main", "lem:a"], [("thm:main", "statement", "main"), ("lem:a", "statement", "a")],
                     [("main", "a", "type"), ("main", "a", "value")])
    edge, = result["edges"]
    assert edge["status"] == "assembly-forward"
    assert edge["witnesses"]["value-exclusive"]["path"] == [["main", "a", "value"]]


@pytest.mark.parametrize("descr, row, relevant", [
    ("untracked PDF", "?? paper/main.pdf", False),
    ("untracked notes", "?? notes.txt", False),
    ("tracked changes", " M paper/main.tex", True),
    ("untracked Lean input", "?? EvenHoleFreeGraphs/New.lean", True),
    ("untracked TeX input", "?? paper/new.tex", True),
    ("old collapsed directory", "?? EvenHoleFreeGraphs/new/", True),
    ("untracked toolchain", "?? lean-toolchain", True),
])
def test_relevant_status(descr: str, row: str, relevant: bool) -> None:
    assert bool(relevant_status([row])) == relevant
