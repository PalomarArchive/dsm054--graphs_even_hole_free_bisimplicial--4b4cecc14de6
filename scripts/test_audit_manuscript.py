"""Source-level correspondence audit tests, requiring no Lean installation."""

from pathlib import Path

import pytest

from audit_manuscript import (
    Annotation,
    audit_inventory,
    paper_labels,
    render_index,
    source_annotations,
    validate,
)


def test_correspondence(tmp_path: Path) -> None:
    """Nested namespaces, joint statements, proof roles and input order."""
    paper = tmp_path / "paper"
    paper.mkdir()
    (paper / "main.tex").write_text(r"\input{first} \input{second}")
    (paper / "first.tex").write_text(r"\label{lem:one}")
    (paper / "second.tex").write_text(r"\label{cor:two}")
    lean = tmp_path / "EvenHoleFreeGraphs"
    lean.mkdir()
    (lean / "Example.lean").write_text(
        "namespace EvenHoleFreeGraphs\nnamespace Inner\n"
        "/-- A result.\nManuscript statement: `lem:one`.\n"
        "Manuscript proof: `cor:two`.\n-/\ntheorem a : True := trivial\n"
        "end Inner\n"
        "/-- Manuscript statement: `lem:one`.\n"
        "Manuscript statement: `cor:two`.\n-/\n"
        "theorem b : True := trivial\nend EvenHoleFreeGraphs\n"
    )
    labels = paper_labels(tmp_path)
    annotations = source_annotations(tmp_path)
    grouped = validate(labels, annotations)
    assert list(labels) == ["lem:one", "cor:two"]
    assert len(annotations) == 4
    assert {a.name for a in grouped["lem:one"]} == {"EvenHoleFreeGraphs.Inner.a", "EvenHoleFreeGraphs.b"}
    assert "EvenHoleFreeGraphs.Inner.a" in render_index(labels, grouped)
    assert render_index(labels, grouped).index("lem:one") < render_index(labels, grouped).index("cor:two")


@pytest.mark.parametrize(
    "descr, tags, message",
    [
        ("proof-only", [Annotation("lem:a", "proof", "a", "A.lean")], "Missing statement"),
        ("unknown label", [Annotation("lem:b", "statement", "b", "B.lean")], "Unknown manuscript"),
    ],
)
def test_invalid_coverage(descr: str, tags: list[Annotation], message: str) -> None:
    with pytest.raises(ValueError, match=message):
        validate({"lem:a": "paper/a.tex"}, tags)


def test_inventory() -> None:
    annotation = Annotation("lem:a", "statement", "EvenHoleFreeGraphs.a", "EvenHoleFreeGraphs/A.lean")
    inventory = {"EvenHoleFreeGraphs.a": {"module": "EvenHoleFreeGraphs.A", "roots": []}}
    assert audit_inventory([annotation], {"inventory": inventory}) == ["EvenHoleFreeGraphs.a"]
    inventory["EvenHoleFreeGraphs.a"]["roots"] = ["main"]
    assert audit_inventory([annotation], {"inventory": inventory}) == []
    with pytest.raises(ValueError, match="missing from kernel"):
        audit_inventory([annotation], {"inventory": {}})


def test_example_correspondence(tmp_path: Path) -> None:
    """Examples have stable labels just like theorem statements."""
    paper = tmp_path / "paper"
    paper.mkdir()
    (paper / "main.tex").write_text(r"\label{ex:boundary}")
    lean = tmp_path / "EvenHoleFreeGraphs" / "Boundary"
    lean.mkdir(parents=True)
    (lean / "Example.lean").write_text(
        "namespace EvenHoleFreeGraphs.Boundary\n"
        "/-- Manuscript statement: `ex:boundary`. -/\n"
        "theorem a : True := trivial\nend EvenHoleFreeGraphs.Boundary\n"
    )
    labels = paper_labels(tmp_path)
    annotations = source_annotations(tmp_path)
    grouped = validate(labels, annotations)
    assert grouped["ex:boundary"] == [
        Annotation("ex:boundary", "statement", "EvenHoleFreeGraphs.Boundary.a",
                   "EvenHoleFreeGraphs/Boundary/Example.lean")
    ]
    assert "ex:boundary" in render_index(labels, grouped)
