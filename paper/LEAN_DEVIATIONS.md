# Manuscript–Lean deviations

Companion to [LEAN_CORRESPONDENCE.md](LEAN_CORRESPONDENCE.md).
This record describes remaining differences in mathematical formulation
and proof presentation, rather than the history of their alignment.

## Statement fidelity

The independent [Challenge](../Challenge.lean) specifies the inductive
hole theorem, the two unconditional protection assertions individually
and jointly, and the nonempty-graph bisimplicial-vertex corollary.
[Solution](../Solution.lean) imports the production proof.

The intended scope in both representations is all finite simple
even-hole-free graphs, with witnesses bisimplicial in the original graph.
Strong induction discharges the smaller-order hypothesis in the
unconditional targets.

- The original closed-neighbourhood definition of bisimpliciality is
  equivalent to the open-neighbourhood definition used here: remove the
  vertex from both covering cliques, or add it to either.
- Finiteness ensures ordinary set cardinality. Antineighbourhoods exclude
  the protected vertices themselves.
- Same-universe quantification over smaller finite vertex types does not
  restrict graph-theoretic generality.

## Remaining differences

| Manuscript | Formal counterpart | Difference |
| --- | --- | --- |
| `lem:five-wheel` | [FiveWheel.lean](../EvenHoleFreeGraphs/Core/FiveWheel.lean) | Informal pentagon symmetry is implemented by explicit dihedral normalization and finite label facts on Fin 5. |
| `lem:gate` | [SupportFamilies.lean](../EvenHoleFreeGraphs/Connectors/SupportFamilies.lean), [DirectSupportJoin.lean](../EvenHoleFreeGraphs/Connectors/DirectSupportJoin.lean) | The generic support propagation takes the nonadjacent-partner condition as a hypothesis; the applications supply it from the definition of the nonuniversal family (`nonuniversalFamily_partner`). The gate conclusions are split into separate declarations. |
| `lem:convexity` | [ContactConvexity.lean](../EvenHoleFreeGraphs/Connectors/ContactConvexity.lean) | The formal lemma does not assume the endpoints are distinct, so length-zero connectors are included; the general argument covers them without a separate case. |
| `lem:even-bridge` | [IntervalBridge.lean](../EvenHoleFreeGraphs/Connectors/IntervalBridge.lean) | The two possible orders of the disjoint contact intervals are expressed as a disjunction, with explicit index bounds and parity arithmetic. |
| `lem:avoid-endpoint` | [ConnectorSwitch.lean](../EvenHoleFreeGraphs/Hole/ConnectorSwitch.lean) | Interior avoidance is packaged as membership in the antineighbourhood of the enlarged rim rather than separate disjointness and nonadjacency conditions. |
| `lem:rim-parity-table` | [ExteriorJoin.lean](../EvenHoleFreeGraphs/Hole/ExteriorJoin.lean), [MarkerParityOriginal.lean](../EvenHoleFreeGraphs/Hole/MarkerParityOriginal.lean) | Five rows are separate declarations. Binary parity is expressed using remainders and inequalities; the distinct leaf indices in R4 specialize to the two binary classes when nonempty. Path reversal handles endpoint order. |
| `lem:retained-U` | [ProtectorReplacement.lean](../EvenHoleFreeGraphs/Edge/ProtectorReplacement.lean), [BoundaryData.lean](../EvenHoleFreeGraphs/Edge/BoundaryData.lean) | The pointwise retained-neighbourhood equivalence and boundary classification supply the expanded set identities used in the paper; those identities need not be separate declarations. |
| `lem:uniform-incidence` | [UniformIncidence.lean](../EvenHoleFreeGraphs/Edge/UniformIncidence.lean) | The formal interface exposes disjointness and strict support inclusion directly; the manuscript uses the required incidence implications. |

The formal proof also makes induced-embedding cardinality bounds,
restriction and restoration certificates, finite path indices, and
symmetry normalization explicit. General construction lemmas may be
used by specialization, and a single manuscript argument may correspond
to several formal declarations. These differences do not require
different graph-theoretic proof strategies.

## Verification and scope

The generated correspondence index checks declaration references and
distinguishes statement declarations from supporting proof declarations.
It does not certify literal equivalence of every clause or independently
verify the mathematical exposition. Build, axiom and Comparator
verification concern the formal development; they do not by themselves
verify the manuscript. Consult the repository's current verification
instructions in the [README](../README.md) for reproducible checks.

## Maintenance

When changing a mathematical statement or proof strategy, review the
corresponding manuscript passage and figures, update this record if a
meaningful difference remains, and regenerate the correspondence index
after changing annotations. Historical alignment work is preserved in
Git rather than duplicated here.
