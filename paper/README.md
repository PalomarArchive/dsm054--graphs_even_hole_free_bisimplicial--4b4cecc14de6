# Manuscript

Title: **Even-hole-free graphs always had bisimplicial vertices**,
a reference to Chudnovsky and Seymour's 2023 title.

## Licence

The manuscript is made available under the [Creative Commons Attribution 4.0 International licence](LICENSE), to the extent that copyright and similar rights subsist and are held by the author.

This covers the original manuscript text, illustrations and source bundle,
including the resulting PDF. Third-party material retains its own terms.
See [LICENSING.md](../LICENSING.md) for the scope of the separate
Apache-2.0 licence for the Lean development.

## Mathematical source

The manuscript presents the mathematical argument formalized in the
production Lean library. Stable LaTeX labels and declaration annotations
identify corresponding results and supporting proof steps. The generated
correspondence index provides navigation, and the deviations document
records remaining differences in formulation and presentation.

## Lean correspondence

See [LEAN_DEVIATIONS.md](LEAN_DEVIATIONS.md) for the known mathematical
proof differences.


The declaration docstrings are the source of truth for navigation between the
manuscript and the formalization. Use the stable LaTeX labels, never rendered
lemma numbers. Add `Manuscript statement: ` followed by the label in backticks
and a full stop for declarations contributing to a stated result; use
`Manuscript proof: ` for supporting steps. A result can have multiple
declarations and a declaration can carry multiple labels. Do not introduce
numbered wrapper theorems solely for this purpose.

Regenerate [LEAN_CORRESPONDENCE.md](LEAN_CORRESPONDENCE.md) after editing
annotations or adding/removing manuscript result labels:

```sh
python3 scripts/audit_manuscript.py
python3 scripts/audit_manuscript.py --check
# Optionally cross-check with a current kernel dependency inventory:
python3 scripts/audit_manuscript.py --check --dependency-audit /tmp/production-deps.json
```

The source check detects duplicate, malformed, missing and dangling annotations;
the optional inventory check verifies declaration names and reports annotations
outside the selected production roots (`--strict-roots` makes those fatal).
Statement annotations identify mathematical counterparts, including component
claims and specializations; they do not assert literal statement equivalence.
The audit does not certify equivalence or completeness clause by clause.

### Manuscript-level dependency review

After a clean build, export a current kernel dependency inventory and project
it onto manuscript statements:

```sh
python3 scripts/audit_dependencies.py \
  --output /tmp/production-deps.json
python3 scripts/audit_manuscript_dependencies.py /tmp/production-deps.json \
  --output /tmp/manuscript-deps.json \
  --markdown /tmp/manuscript-review.md
```

The projection follows exact declaration paths until reaching another
annotated statement. Proof-only tags and unannotated intermediate
declarations are transparent; a declaration shared with the current
statement is both an ambiguous boundary and an internal step. Each
reported edge retains a kernel path, with its edge kinds, as evidence.
The report distinguishes value-only paths from mixed type/structural
paths and exclusive from shared statement endpoints. It flags forward
dependencies for review, separating the expected introductory and
induction-assembly forward edges. It also identifies annotations outside
the production roots and proof tags not reachable from their statement
declarations.

This is a review aid, not a proof-order validator. Do not take transitive
closure of the label graph: two edges sharing a label can have unrelated
Lean endpoints. A forward edge can reflect a stronger formal statement
or a joint result, not a manuscript error. Likewise, absence of an
incoming edge is not evidence that a result is redundant. The report
does not compare LaTeX citations with kernel references.

Use a fresh export from the same checkout with no tracked modifications
or untracked Lean/LaTeX inputs. Untracked build products and notes do not
invalidate provenance; `--allow-stale` permits
explicitly marked exploratory runs with older or replayed inventories.
Keep these revision-specific reports outside the tracked source tree.

## Building the illustrated manuscript

From the repository root:

```sh
bash paper/build.sh              # check SVGs, export figure PDFs, check layout, compile
bash paper/build.sh --force-pdf  # re-export every figure PDF
```

`make -C paper` runs the same script.

Requirements: Python 3, `rsvg-convert` (Debian/Ubuntu: `librsvg2-bin`),
`latexmk`, and the TeX packages `main.tex` loads. Inkscape is optional: it
enables the label layout check in `figures/check_layout.py`, which otherwise
skips with a warning. The script stops if the SVGs are stale, so run
`python3 paper/figures/generate.py` first after editing `scenes.json` or
`style.css`.

The figure export uses rsvg-convert on the checked-in SVGs. LaTeX
includes these PDFs using graphicx, without shell escape or an SVG-specific
TeX package. The PDFs are build products; edit scenes.json and style.css
rather than the PDFs. The generator stores ignored content fingerprints
alongside the PDFs and skips unchanged exports, preserving their bytes
and modification times. Missing or changed SVGs/PDFs are exported again.
After changing rsvg-convert, fonts or the rendering environment, force a
fresh export with `python3 paper/figures/generate.py --pdf --force-pdf`.
This is incremental export caching, not a guarantee of byte-identical
PDFs across forced exports or different rendering environments.
