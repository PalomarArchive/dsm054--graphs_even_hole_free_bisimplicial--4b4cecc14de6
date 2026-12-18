# Semantic validation

Run separately from the production build:

```sh
lake build Validation
lake env lean Validation/Audit.lean
```

The library imports **Challenge**, not Solution or EvenHoleFreeGraphs's production
modules. It checks the definitions used in the independent statement of
record. None of the five Challenge theorem placeholders is used. The
audit prints the axioms of representative tests; there must be no
`sorryAx` or `Lean.ofReduceBool`/native-code trust assumptions.
The finite calculations use kernel `decide`, not `native_decide`.

## Approach

- Fixtures are explicit undirected edge lists, independent of the
  predicates under test.
- Positive holes are witnessed by concrete cyclic embeddings, including
  a reversed/relabelled pentagon and an induced six-hole in the Petersen
  graph. Negative cases use a necessary two-regular induced-subgraph
  certificate enumerating finite subsets, not the production proof.
  Two-regularity alone is not asserted to characterize holes.
- Bisimpliciality is independently reduced to a finite search for a
  partition of the open neighbourhood into two cliques. The equivalence
  accounts for overlapping covers allowed by the Challenge definition.
- Protection conclusions are checked using finite subsets and explicit
  witness searches; negative examples outside the EHF hypothesis prevent
  vacuous definitions from passing. SmallerGraphs is checked at orders
  zero and one, with genuinely quantified vertex types.

## Coverage

| Definition | Positive and negative/boundary checks |
|---|---|
| IsHoleOfLength / IsHole | C4, C5, C6, C7, triangle exclusion, wrong length and wrong vertex set, chorded square, wheel rim and Petersen six-hole |
| EvenHoleFree | Empty, isolated, path, claw, complete, chorded square, odd cycles, wheel and tail; C4, C6 and Petersen fail |
| antineighborhood | Empty protector, isolated protected vertices, independent pair, edge, dominating centre, dominating hole, exactly one residual vertex |
| Bisimplicial | Isolated, paths, complete graphs, cycles, claw leaves and wheel rim; claw centre, wheel centre and every K3,3 vertex fail |
| HoleConclusion | Empty graph; pendant-vertex pentagon, five-wheel and wheel with isolate; square (not EHF) also holds; false for disjoint C4 and K3,3 |
| CliqueConclusion | Empty/singleton/edge cases, claw and wheel with isolate; false for K3,3 with the empty protector |
| SmallerGraphs | Orders zero and one; strict size bound and vacuity on empty types |

The five-wheel centre is a particularly important negative test:
it is claw-free at the centre but its neighbourhood cannot be covered
by two cliques. A claw-only characterization would be wrong in general.

The square satisfies both protection conclusions but is not even-hole-free.
This distinguishes the hypothesis from the conclusions. The test suite
does not claim to prove the general theorem by examples.

## Maintenance

Keep this library independent of production lemmas. Add fixtures whenever
a definition is changed or a subtle boundary condition is discovered.
A successful Validation build is evidence of semantic fidelity, not a
replacement for the manual statement audit, Comparator, or the kernel
proof. Build and audit results for a given revision belong in the
verification record for that revision.
