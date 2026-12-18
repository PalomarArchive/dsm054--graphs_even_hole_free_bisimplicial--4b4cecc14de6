#!/usr/bin/env python3
"""Project exact kernel paths onto stable manuscript result labels.

Edges point from a result to a dependency. This is a diagnostic, not a
proof-order or statement-equivalence checker. Do not take the transitive
closure of the projected graph: many-to-many labels can introduce cycles.

Inputs:
  - dependency_audit: positional. The JSON report written by
    audit_dependencies.py.
  - Manuscript labels come from the paper's input/label tree, and Lean
    declarations from their docstring annotations (audit_manuscript.py).

Provenance gate. The report must come from the current checkout, or the run
exits 1. Required: checkout_revision equals git HEAD; raw_reused is false; and
neither the report's checkout_status nor the current working tree has relevant
changes. Tracked changes are always relevant. Untracked entries count when they
end in .lean, .tex or .bib, or are directories, or when they are lean-toolchain,
lake-manifest.json or lakefile.toml. Build products and logs do not count.
--allow-stale runs anyway: the JSON gets provenance_warning: true, and the
Markdown opens with a warning. Use it for exploration only.

Outputs:
  --output (required) JSON with nodes (labels, files, statement declarations),
      edges (status plus witnessed kernel paths), outside_root_union,
      labels_without_active_statement, unreachable_proof_annotations,
      labels_without_incoming_edge, and the provenance fields.
  --markdown (optional) human-readable review of the same edges.

Edge status (a status is a review aid, not a verdict on the manuscript):
  assembly-forward   source is an assembly result (ASSEMBLY); forward is expected.
  review-forward     forward edge with an exclusive-endpoint proof-body path.
  ambiguous-forward  forward edge through shared labels, or through type or
                     structural paths only.
  backward           target precedes source in paper order.
"""

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import subprocess

from audit_manuscript import Annotation, audit_inventory, paper_labels, source_annotations, validate

ASSEMBLY = {
    "thm:main", "thm:hole-induction", "thm:edge-induction",
    "thm:clique-induction", "lem:clique-induction",
}


def boundary_paths(
    start: str, label: str, owners: dict[str, set[str]],
    adjacency: dict[str, list[tuple[str, str]]], *, value_only: bool,
):
    """Yield shortest witnessed paths to other statement boundaries.

    Stop at exclusively external statement declarations. A shared declaration
    that also belongs to this result is an internal step as well as an
    ambiguous boundary. Proof-only annotations never stop traversal.
    """
    previous: dict[str, tuple[str, str] | None] = {start: None}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        labels = owners.get(current, set())
        if current != start and labels - {label}:
            path = []
            node = current
            while previous[node] is not None:
                parent, kind = previous[node]
                path.append([parent, node, kind])
                node = parent
            yield current, list(reversed(path))
            if label not in labels:
                continue
        for target, kind in adjacency.get(current, []):
            if (value_only and kind != "value") or target in previous:
                continue
            previous[target] = (current, kind)
            queue.append(target)


def reachable(start: set[str], adjacency: dict[str, list[tuple[str, str]]]) -> set[str]:
    """Exact declaration reachability, including all edge kinds."""
    seen = set(start)
    pending = list(start)
    while pending:
        for target, _ in adjacency.get(pending.pop(), []):
            if target not in seen:
                seen.add(target)
                pending.append(target)
    return seen


def project(labels: dict[str, str], annotations: list[Annotation], data: dict) -> dict:
    """Build a witnessed projection over the audited production root union."""
    grouped = validate(labels, annotations)
    outside = audit_inventory(annotations, data)
    active = {n for n, info in data["inventory"].items() if info["roots"]}
    adjacency = defaultdict(list)
    kinds = {"value": 0, "type": 1, "structural": 2}
    for source, target, kind in data["local_edges"]:
        if source in active and target in active:
            adjacency[source].append((target, kind))
    for neighbors in adjacency.values():
        neighbors.sort(key=lambda e: (e[0], kinds[e[1]]))

    owners = defaultdict(set)
    statements = defaultdict(set)
    for a in annotations:
        if a.role == "statement" and a.name in active:
            owners[a.name].add(a.label)
            statements[a.label].add(a.name)

    # A witness is a real kernel path, not a path in a many-to-many quotient.
    # Keep the shortest witness for each pair and evidence class.
    witnesses = defaultdict(dict)
    for label in labels:
        for start in sorted(statements[label]):
            for value_only in (True, False):
                for end, path in boundary_paths(start, label, owners, adjacency, value_only=value_only):
                    body = all(edge[2] == "value" for edge in path)
                    shared = len(owners[start]) > 1 or len(owners[end]) > 1
                    evidence = ("value" if body else "mixed") + ("-shared" if shared else "-exclusive")
                    for target in sorted(owners[end] - {label}):
                        best = witnesses[label, target].get(evidence)
                        if best is None or (len(path), path) < (len(best["path"]), best["path"]):
                            witnesses[label, target][evidence] = {
                                "source_labels": sorted(owners[start]),
                                "target_labels": sorted(owners[end]),
                                "path": path,
                            }

    order = {label: i for i, label in enumerate(labels)}
    edges = []
    for (source, target), evidence in sorted(witnesses.items(), key=lambda item: tuple(order[x] for x in item[0])):
        forward = order[source] < order[target]
        if not forward:
            status = "backward"
        elif source in ASSEMBLY:
            status = "assembly-forward"
        elif "value-exclusive" in evidence:
            status = "review-forward"
        else:
            status = "ambiguous-forward"
        edges.append({"source": source, "target": target, "status": status, "witnesses": evidence})

    unreachable_proof_tags = []
    for label in labels:
        closure = reachable(statements[label], adjacency)
        unreachable_proof_tags.extend(
            {"label": label, "name": a.name}
            for a in grouped[label] if a.role == "proof" and a.name not in closure
        )
    incoming = {edge["target"] for edge in edges}
    return {
        "checkout_revision": data.get("checkout_revision"),
        "checkout_status": data.get("checkout_status"),
        "raw_reused": data.get("raw_reused"),
        "audited_roots": sorted(data.get("root_results", {})),
        "nodes": [{"label": label, "file": path, "statements": sorted(statements[label])}
                  for label, path in labels.items()],
        "edges": edges,
        "outside_root_union": outside,
        "labels_without_active_statement": [label for label in labels if not statements[label]],
        "unreachable_proof_annotations": unreachable_proof_tags,
        "labels_without_incoming_edge": [label for label in labels if label not in incoming],
    }


def render_markdown(result: dict) -> str:
    """Summarize review candidates and retain witnesses in the JSON report."""
    lines = ["# Manuscript dependency review", "", f"Kernel export: `{result['checkout_revision']}`", "",
             "Edges are witnessed dependencies between annotated statement declarations, not textual citations.",
             "Review-forward means an exclusive-endpoint proof-body path to a later result; it does not establish a manuscript error.",
             "Assembly-forward is expected for introductory or induction-assembly results.",
             "Ambiguous-forward involves shared labels or type/structural paths. Do not infer dependencies by chaining label edges.", ""]
    for status in ("review-forward", "ambiguous-forward", "assembly-forward", "backward"):
        rows = [e for e in result["edges"] if e["status"] == status]
        lines.extend([f"## {status} ({len(rows)})", ""])
        for e in rows:
            evidence = e["witnesses"]
            kind = min(evidence, key=lambda k: (k != "value-exclusive", len(evidence[k]["path"]), k))
            path = evidence[kind]["path"]
            witness = " → ".join(f"`{n}`" for n in [path[0][0], *(edge[1] for edge in path)])
            lines.append(f"- `{e['source']}` → `{e['target']}` ({kind}): {witness}")
        lines.append("")
    for key in ("outside_root_union", "labels_without_active_statement", "unreachable_proof_annotations", "labels_without_incoming_edge"):
        rows = result[key]
        lines.extend([f"## {key.replace('_', ' ')} ({len(rows)})", ""])
        lines.extend(f"- `{row['label']}`: `{row['name']}`" if isinstance(row, dict) else f"- `{row}`" for row in rows)
        lines.append("")
    lines.append("A label without an incoming edge is not necessarily unused: unnumbered arguments, shared statements and headline results may account for it.")
    return "\n".join(lines) + "\n"


def relevant_status(rows: list[str]) -> list[str]:
    """Retain tracked changes and untracked potential proof/manuscript inputs.

    Build products, logs and notes do not invalidate a kernel export.
    Untracked directories in older porcelain exports are conservatively
    treated as possible input directories.
    """
    return [
        row for row in rows
        if not row.startswith("?? ")
        or row[3:].strip('"').endswith((".lean", ".tex", ".bib", "/"))
        or Path(row[3:].strip('"')).name in {
            "lean-toolchain", "lake-manifest.json", "lakefile.toml"
        }
    ]


def main() -> None:
    """Run against a current kernel export; never silently accept another revision."""
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("dependency_audit", type=Path)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--markdown", type=Path)
    parser.add_argument("--allow-stale", action="store_true", help="Allow a mismatched or unverified export for exploratory use.")
    args = parser.parse_args()
    repo = args.repo.resolve()
    try:
        data = json.loads(args.dependency_audit.read_text())
        revision = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        dirty = subprocess.check_output(
            ["git", "-C", str(repo), "status", "--porcelain", "--untracked-files=all"],
            text=True,
        ).splitlines()
        # A replayed raw export is not verified by audit_dependencies.py's checkout metadata.
        stale = (
            data.get("checkout_revision") != revision
            or data.get("raw_reused", True)
            or "checkout_status" not in data
            or bool(relevant_status(dirty))
            or bool(relevant_status(data.get("checkout_status", [])))
        )
        if stale and not args.allow_stale:
            raise ValueError("Export provenance is not a clean current checkout; regenerate or use --allow-stale")
        result = project(paper_labels(repo), source_annotations(repo), data)
        result["current_revision"] = revision
        result["provenance_warning"] = bool(stale)
        args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
        if args.markdown:
            prefix = "**Warning: export provenance is unverified.**\n\n" if stale else ""
            args.markdown.write_text(prefix + render_markdown(result))
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Manuscript dependency audit: {exc}\n")
    print(f"{len(result['nodes'])} labels, {len(result['edges'])} witnessed edges; "
          f"{sum(e['status'] == 'review-forward' for e in result['edges'])} forward review candidates.")


if __name__ == "__main__":
    main()
