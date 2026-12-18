"""Lean docstring tag parsing tests, requiring no Lean installation."""

from pathlib import Path

import pytest

from lean_annotations import source_annotations


def test_nested_names(tmp_path: Path) -> None:
    """Namespaces qualify names; joint statements give one annotation each."""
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
    annotations = source_annotations(tmp_path)
    assert len(annotations) == 4
    assert {a.name for a in annotations if a.label == "lem:one"} == {
        "EvenHoleFreeGraphs.Inner.a", "EvenHoleFreeGraphs.b",
    }


@pytest.mark.parametrize(
    "descr, source, message",
    [
        ("typo", "/-- Manuscript statement: `lem:a`\n-/\ntheorem a : True := trivial", "Malformed"),
        ("orphan", "/-- Manuscript statement: `lem:a`. -/\n#check True", "no declaration"),
        ("not docstring", "-- Manuscript statement: `lem:a`.", "outside a declaration"),
    ],
)
def test_invalid_source(tmp_path: Path, descr: str, source: str, message: str) -> None:
    lean = tmp_path / "EvenHoleFreeGraphs"
    lean.mkdir()
    (lean / "A.lean").write_text(source)
    with pytest.raises(ValueError, match=message):
        source_annotations(tmp_path)
