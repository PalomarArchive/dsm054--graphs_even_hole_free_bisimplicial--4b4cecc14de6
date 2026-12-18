# Boundary examples

The formal counterexamples in [Sharpness.lean](Sharpness.lean) and
[Restoration.lean](Restoration.lean) correspond to the numbered examples
in the companion manuscript. Its [correspondence index](../../paper/LEAN_CORRESPONDENCE.md)
lives in `paper/`, which code-only snapshots omit.

[examples.g6](examples.g6) contains one graph per line in
[McKay's graph6 format](https://users.cecs.anu.edu.au/~bdm/data/formats.txt),
without headers, comments or names. Vertices are numbered from zero as
in the Lean edge lists; the original seven-vertex example is the induced
restriction of `triangleProtector` to vertices 0 through 6.

| Line | Graph | graph6 | Protector / distinguished vertex |
| --- | --- | --- | --- |
| 1 | Original subdivided K4 (Addario-Berry et al., 2008) | `F{O_w` | Triangle 0,1,2; sole eligible vertex 6 |
| 2 | `triangleProtector` | `G{O_~?` | Triangle 0,1,2 or chorded cycle 0,1,2,7; sole eligible vertex 6 |
| 3 | `petersen` | `IheA@GUAo` | Edge 0,1; no bisimplicial vertex |
| 4 | `pentagonAndK33` | `Jhc???F@oM?` | Hole 0,1,2,3,4; residual 5–10 |
| 5 | `pentagon` | `Dhc` | Whole graph is the protecting hole |
| 6 | `originalClaw` | `Cs` | Centre 0 |
| 7 | `completedClaw` | `C{` | Centre 0; edge 1,2 added |

To visualize a graph in SageMath, for example:

```python
Graph("G{O_~?").show(vertex_labels=True)
```

To load the entire file, read each line and construct a `Graph` from its string.

The first graph is included for historical comparison; the eight-vertex
extension, rather than a separate seven-vertex theorem, is the formalized
clique-size sharpness example.
