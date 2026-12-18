# Editable SVG figures

These are schematic explanatory figures based on the current manuscript,
not raster image traces. The source of truth for the
mathematics is the proof. The diagrams use the shared style.css and
declarative scenes.json. Coordinates are in SVG viewBox units. Each item is
[tag, attributes, optional text]. Text in a `math` label is all mathematics;
in any other label, mathematics goes between `$...$`, and a subscript outside
it is an error. In mathematics, `_{...}` and `^{...}` give subscripts and
superscripts (nestable, e.g. `N_{G_{0}}`), `\rm{...}` gives upright words
(`\rm{anti}`, `U_{\rm{part}}`), letters are italic and everything else is
upright. Write indices as `_{0}`, not Unicode subscript digits. Change
coordinates or labels in scenes.json, or change the palette and typography globally in style.css.

```sh
python paper/figures/generate.py
python paper/figures/generate.py --check
```

SVG regeneration requires only Python 3. All generated SVGs are
standalone. The manuscript uses vector PDF exports in the same directory,
which are generated with `rsvg-convert` (Debian/Ubuntu: `librsvg2-bin`):

```sh
python paper/figures/generate.py --pdf
```

This keeps the LaTeX build independent of shell escape. Run `bash paper/build.sh`
(or `make -C paper`) to export and compile the manuscript together. The PDF exports are ignored
by Git; SVGs remain the editable source.

- rim-routes: parity of rim routes and avoidance of leaf bases
- completion: adjacent markers and completed hat join
- contact-convexity: D01
- common-support-intervals: D07
- pivot-component: D06 (a), pivot component and boundary sets
- pivot-final-restriction: D06 (b), final induced restriction
- protector-replacement: D08/D09, boundary of D and the new vertex r
- protector-closure: mixed four-edge closure in the protector replacement
- maximal-support-separator: D11 (neutral separator and singleton contact)
- final-shortening: D12 (odd bypass and reduced graph)
- anchored-restoration: two-clique cover extension and pivot anchor
- boundary-hat-descent: common boundary side and strict hat descent
- attachment-base-geometry: rim profiles and the common hat edge
- conventions: legend of line styles (notation guide)
- proof-roadmap: simultaneous induction at a fixed order (introduction)
- five-wheel-closures: five-wheel contact exclusion, opposite-parity closures of the external path
- even-bridges: even-bridge geometry, intersecting and disjoint contact intervals
- gate-activation: gate activation, forced edge and opposite-parity connectors
- clone-pair: clone-pair geometry, two clones with adjacent bases
- no-covering-pair: no-covering-pair argument, final claw at the second deletion witness
- common-clique-bridge: common-clique argument, restricted even bridge

Line styles follow the legend in `conventions` (shown in the notation guide):
class `edge` original edge; `forced` (blue dash-dot) original edge forced by
the argument; `new` (blue dashed; `new-focus` heavier, for a completed edge that
is also the protector) edge added by a graph modification; `contact` (grey
dotted) schematic path or contact; `nonedge` plus a `cross` mark for an absent or
excluded adjacency; `focus` (heavy blue) the cycle or path used in the argument.
The emphasis width is shared by `focus` and `new-focus` (4.2 viewBox units,
compared with 1.8 for `edge`). New scenes may also use a `highlight` modifier
with a base edge class, for example `edge highlight`, `new highlight` or
`forced highlight`, preserving the base dash pattern. Existing `focus` and
`new-focus` remain supported; the latter retains its longer dashes.
Set diagrams show selected incidences only, not full adjacency matrices.

## Layout checks

After changing geometry, run `python paper/figures/check_layout.py`. It needs Inkscape;
without it the check is skipped with a warning and exits 0, so the layout is then unchecked.
It checks actual text bounding boxes for label-label collisions and clipping.
This supplements, rather than replaces, visual checking of graph edges and regions.
