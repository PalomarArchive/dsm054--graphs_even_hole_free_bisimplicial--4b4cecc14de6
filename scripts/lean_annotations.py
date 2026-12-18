"""Read manuscript-label annotations from Lean declaration docstrings.

Declarations carry `Manuscript statement: `label`.` or `Manuscript proof:
`label`.` tags in their docstrings. This module parses those tags and rejects
malformed, orphaned or misplaced ones. It reads only the Lean sources, never
the manuscript, so it works without the paper.

Used by audit_dependencies.py (Boundary roots) and by audit_manuscript.py,
which matches the labels against the manuscript.
"""

from dataclasses import dataclass
from pathlib import Path
import re

LABEL = r"(?:thm|lem|cor|obs|ex):[A-Za-z0-9_.:-]+"
TAG = re.compile(r"Manuscript (statement|proof): `(" + LABEL + r")`\.")
DOC = re.compile(r"(?ms)^/--(?P<body>(?:(?!-/).)*)-/")
DECL = re.compile(
    r"\s*(?:@\[[^\]\n]+\]\s*)*"
    r"(?:(?:private|protected|noncomputable|public|unsafe)\s+)*"
    r"(?:theorem|lemma|structure|def|abbrev|inductive)\s+"
    r"(?P<name>[\w.']+)"
)
SCOPE = re.compile(
    r"(?m)^(?:namespace\s+([\w.']+)|(?:@\[expose\]\s+public\s+)?section"
    r"(?:[ \t]+([\w.']+))?|end(?:[ \t]+([\w.']+))?)[ \t]*$"
)


@dataclass(frozen=True, order=True)
class Annotation:
    """A declaration's role for a manuscript result."""

    label: str
    role: str
    name: str
    path: str


def qualified_name(source: str, position: int, name: str) -> str:
    """Resolve names in the repository's explicit namespace convention."""
    if name.startswith("_root_."):
        return name.removeprefix("_root_.")
    scopes: list[tuple[str, str | None]] = []
    for m in SCOPE.finditer(source, 0, position):
        namespace, section, end = m.groups()
        if namespace:
            scopes.append(("namespace", namespace))
        elif m.group().lstrip().startswith("end"):
            if scopes:
                kind, opened = scopes.pop()
                if end and opened and end != opened:
                    raise ValueError(f"Mismatched scope: {opened}, end {end}")
        else:
            scopes.append(("section", section))
    return ".".join([n for kind, n in scopes if kind == "namespace" and n] + [name])


def source_annotations(repo: Path) -> list[Annotation]:
    """Find tags in declaration docstrings, rejecting malformed or orphan tags."""
    annotations = []
    for path in sorted((repo / "EvenHoleFreeGraphs").rglob("*.lean")):
        source = path.read_text()
        relative = path.relative_to(repo).as_posix()
        seen = 0
        for doc in DOC.finditer(source):
            body = doc["body"]
            if "Manuscript statement:" not in body and "Manuscript proof:" not in body:
                continue
            tags = list(TAG.finditer(body))
            marker_count = body.count("Manuscript statement:") + body.count("Manuscript proof:")
            if len(tags) != marker_count:
                raise ValueError(f"Malformed manuscript annotation in {relative}")
            decl = DECL.match(source, doc.end())
            if not decl:
                raise ValueError(f"Annotated docstring has no declaration in {relative}")
            name = qualified_name(source, doc.start(), decl["name"])
            annotations.extend(
                Annotation(tag[2], tag[1], name, relative) for tag in tags
            )
            seen += marker_count
        if seen != source.count("Manuscript statement:") + source.count("Manuscript proof:"):
            raise ValueError(f"Manuscript tag outside a declaration docstring in {relative}")
    if len(annotations) != len(set(annotations)):
        raise ValueError("Duplicate manuscript annotation")
    return sorted(annotations)
