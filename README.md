# Even-hole-free graphs always had bisimplicial vertices

> **Palomar submission:** the Palomar submission is a code-only snapshot
> and does not include the paper. For technical reasons the `paper/`
> directory is kept out of that submission. This README is kept unified
> with the full repository, so paper-related references are retained here
> and do not describe material present in the snapshot.

D.S. McNeil — a Lean 4 formalization and companion manuscript proving
both assertions of Addario-Berry, Chudnovsky, Havet, Reed and Seymour's
(2008) Theorem 1.2.

## Result and provenance

In every finite even-hole-free simple graph, the antineighbourhood
of any non-dominating hole or any non-dominating clique of size at most
two contains a vertex bisimplicial in the original graph. A hole is
an induced cycle of length at least four; bisimpliciality means that
the open neighbourhood is the union of two cliques. Empty-clique
protection gives Reed's conjecture for nonempty graphs.

The [2008 paper](https://doi.org/10.1016/j.jctb.2007.12.006) stated both
assertions. Its [2020 corrigendum](https://doi.org/10.1016/j.jctb.2020.02.001)
acknowledged the defect in the hole induction proof.
[Chudnovsky and Seymour (2023)](https://doi.org/10.1016/j.jctb.2023.02.009)
proved the clique assertion. This work adapts local techniques from both
papers but uses neither the 2023 theorem nor its decomposition machinery.
The principal contribution is the hole assertion; re-establishing the
clique assertion gives a self-contained simultaneous proof.

## Statement of record

[Challenge.lean](Challenge.lean) is independent of the production
proof, with deliberate placeholders. [Solution.lean](Solution.lean)
imports the actual proof. [comparator.json](comparator.json) selects:

| Mathematical result | Lean declaration |
|---|---|
| 2008 Theorem 3.1; thm:hole-induction | [`EvenHoleFreeGraphs.hole_protection_induction`](EvenHoleFreeGraphs/Main.lean) |
| 2008 Theorem 1.2(1); thm:main(1) | [`EvenHoleFreeGraphs.hole_protection`](EvenHoleFreeGraphs/Main.lean) |
| 2008 Theorem 1.2(2); 2023 Theorem 1.2; thm:main(2) | [`EvenHoleFreeGraphs.clique_protection`](EvenHoleFreeGraphs/Main.lean) |
| 2008 Theorem 1.2; thm:main | [`EvenHoleFreeGraphs.simultaneous_protection`](EvenHoleFreeGraphs/Induction/Finish.lean) |
| 2008 Theorem 1.1; cor:reed | [`EvenHoleFreeGraphs.exists_bisimplicial`](EvenHoleFreeGraphs/Induction/Finish.lean) |

The smaller-order hypothesis is discharged in the four unconditional
targets. No additional graph-class hypothesis is intended.

## Proof architecture

At each order, first prove the hole assertion, then edge protection,
then singleton and empty-clique protection. The edge step uses the
hole assertion at the current order. Strong induction completes the proof.

- Shared tools: deletion witnesses, domination by induced paths,
  contact convexity, even bridges, gate activation and restoration.
- Hole step: classify attachments, complete the exterior with two
  adjacent markers and select a bisimplicial pivot minimizing its hat
  neighbours, then its closed neighbourhood. The boundary and
  restoration arguments force strict hat descent, a contradiction.
- Edge step: use dominating exclusive connectors and support geometry.
  If an exclusive side is not a clique, a complete residual boundary
  enables protector replacement. Otherwise establish the common-attachment
  clique, then use a maximal unoriented support, clique separator and
  parity-preserving shortening. Both reductions restore bisimpliciality
  in the original graph.
- Assembly: derive singleton and empty protection and discharge the
  smaller-order hypothesis by strong induction.

Detailed lemma correspondence is in the generated manuscript index,
`paper/LEAN_CORRESPONDENCE.md`.

## Navigation

The production modules are organized under
[Core](EvenHoleFreeGraphs/Core), [Connectors](EvenHoleFreeGraphs/Connectors),
[Construction](EvenHoleFreeGraphs/Construction), [Hole](EvenHoleFreeGraphs/Hole),
[Edge](EvenHoleFreeGraphs/Edge) and [Induction](EvenHoleFreeGraphs/Induction).
[Main.lean](EvenHoleFreeGraphs/Main.lean) is the principal entry point.

Manuscript links below point into `paper/`, which code-only snapshots omit.

- [Manuscript guide](paper/README.md)
- [Generated correspondence](paper/LEAN_CORRESPONDENCE.md)
- [Known deviations](paper/LEAN_DEVIATIONS.md)
- [Structured metadata](formalization.yaml)

## Verification

The Lean toolchain and Mathlib dependency are pinned in `lean-toolchain`
and `lake-manifest.json`.

Run every command from the repository root. Lean is installed by elan from
`lean-toolchain`; Mathlib comes from the pinned cache.

### Build the package

```sh
lake exe cache get        # prebuilt Mathlib; avoids compiling it from source
lake build                # default targets: EvenHoleFreeGraphs and Solution
lake build Challenge      # the statement of record (placeholders, see below)
lake build Validation     # semantic validation library (opt-in, not a default target)
```

On a machine with limited memory, build one target at a time rather than
running the full package build.

### Lean audits

```sh
lake env lean scripts/audit_simultaneous.lean > audit.log 2>&1
python3 -u scripts/check_axioms.py audit.log   # permitted axioms only
lake env lean Validation/Audit.lean            # axioms of the validation tests
bash scripts/verify-comparator.sh              # Comparator, paranoid mode
```

`check_axioms.py` fails unless every audited root prints and depends only on
propext, Classical.choice and Quot.sound. The Comparator needs its own install
and a bubblewrap binary: set `COMPARATOR_BWRAP` to one, for example one built by
`bash scripts/ci/install_bwrap.sh <absolute-dir>`. The Challenge placeholders
do not belong to the production proof.

Kernel dependency inventory (run after `lake build`):

```sh
python3 -u scripts/audit_dependencies.py --output dependency_audit.json
```

By default this runs `lake env lean`. To use a resource-control wrapper,
pass `--lean-command 'lake env /path/to/leancap lean'`. The report records the checkout
revision and whether it is clean. `--save-raw FILE` keeps the Lean export for
replay with `--raw FILE`.

Manuscript correspondence check (needs `paper/`):

```sh
python3 scripts/audit_manuscript.py --check
```

### Python tests

```sh
python3 -m pip install -r requirements-dev.txt   # pytest
python3 -m pytest scripts                        # audit tooling; no Lean needed
python3 -m pytest paper/figures                  # if paper/ is present
```

### Paper

```sh
bash paper/build.sh
```

This builds `paper/main.pdf`, including the figure PDFs. It needs `rsvg-convert`
(Debian/Ubuntu: `librsvg2-bin`) and `latexmk`; Inkscape is optional and enables
the label layout check. See [paper/README.md](paper/README.md).

The Comparator and kernel audits exercise the production proof, not the
manuscript. The permitted axioms are propext, Quot.sound and Classical.choice.

Verification results apply only to the revision checked; record the commit
SHA with any verification result. The manual statement audit supplements,
but does not replace, Comparator.

## Mathematical boundary

[EvenHoleFreeGraphs/Boundary](EvenHoleFreeGraphs/Boundary) gives explicit counterexamples
to important strengthenings of the main results and to unjustified
neighbourhood restoration. It is part of the ordinary Lean library,
but outside the headline theorem dependency closure. It is distinct from Validation.
All seven principal Boundary results are linked to numbered manuscript examples
in the [correspondence index](paper/LEAN_CORRESPONDENCE.md). The default kernel
dependency audit includes manuscript-linked Boundary statements as independent
roots, without changing the individual principal proof closures.

## Semantic validation

[Validation/](Validation/README.md) is a separate, opt-in library which
imports the Challenge definitions (not the production proofs).
It uses explicit graph fixtures and independent finite certificates for
holes, parity, neighbourhoods, two-clique covers and protection. Run:

```sh
lake build Validation
lake env lean Validation/Audit.lean
```

The Validation suite must be built and audited at each revision it is
cited for; its representative axiom audit must not depend on the Challenge
placeholders. It supplements the statement audit and Comparator rather
than replacing them.

## Release and licensing

This repository holds both Lean and manuscript sources; code-only snapshots omit `paper/`.
The original material outside `paper/` is licensed under
[Apache-2.0](LICENSE); the original manuscript and its source bundle
in `paper/` are licensed under [CC BY 4.0](paper/LICENSE).
The grants apply to the extent the relevant rights subsist and can
be licensed by the author. See [LICENSING.md](LICENSING.md) for scope
and third-party exceptions.

A code-only snapshot excludes the paper.

## AI assistance

Extensive AI-assisted mathematical exploration, formalization and
manuscript development were directed and reviewed by the author.
See the manuscript declaration and formalization.yaml for details.
The author takes responsibility for the claims and presentation.
