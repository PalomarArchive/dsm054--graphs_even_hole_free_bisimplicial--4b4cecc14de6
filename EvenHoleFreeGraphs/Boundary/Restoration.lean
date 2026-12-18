module

public import EvenHoleFreeGraphs.Boundary.Finite

/-! The central restoration hazard: unchanged neighbour sets alone
do not justify lifting bisimpliciality from a completed graph. -/

@[expose] public section

namespace EvenHoleFreeGraphs.Boundary

/-- The original claw with centre `0`, before edge completion. -/
def originalClaw : SimpleGraph (Fin 4) :=
  edgeGraph [(0,1),(0,2),(0,3)]

/-- The claw with the edge `1–2` added; the neighbours of `0` are
covered by the edge `{1, 2}` and the singleton `{3}`. -/
def completedClaw : SimpleGraph (Fin 4) :=
  edgeGraph [(0,1),(0,2),(0,3),(1,2)]

instance : DecidableRel originalClaw.Adj := by
  unfold originalClaw
  infer_instance

instance : DecidableRel completedClaw.Adj := by
  unfold completedClaw
  infer_instance

/-- Adding an edge between two neighbours of vertex 0 preserves its
neighbour set but creates a false bisimplicial witness. Both graphs
are even-hole-free. This isolates the unjustified neighbourhood
restoration step identified in the 2020 corrigendum to Addario-Berry
et al. (2008); it is not a counterexample to the main theorem.

Manuscript statement: `ex:restoration`. -/
theorem unchanged_neighbors_not_enough :
    EvenHoleFree originalClaw ∧ EvenHoleFree completedClaw ∧
    originalClaw ≤ completedClaw ∧
    originalClaw.neighborSet 0 = completedClaw.neighborSet 0 ∧
    Bisimplicial completedClaw 0 ∧ ¬ Bisimplicial originalClaw 0 := by
  refine ⟨evenHoleFree_of_certificate originalClaw (by decide),
    evenHoleFree_of_certificate completedClaw (by decide),?_,?_,?_,?_⟩
  · exact (by decide : ∀ v w : Fin 4, originalClaw.Adj v w → completedClaw.Adj v w)
  · ext w
    exact (by decide : ∀ w : Fin 4, originalClaw.Adj 0 w ↔ completedClaw.Adj 0 w) w
  · exact bisimplicial_of_cover completedClaw 0 {1,2} {3}
      (by decide) (by decide) (by decide)
  · exact not_bisimplicial_of_claw (show ClawAt originalClaw 0 1 2 3 by decide)

end EvenHoleFreeGraphs.Boundary
