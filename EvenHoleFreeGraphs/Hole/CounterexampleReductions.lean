module

public import EvenHoleFreeGraphs.Induction.CounterexampleReductions

/-! Effectiveness and connectedness for the protected-hole counterexample, using only smaller-order protection. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The effective-attachment half of the original claim (1).
If an attachment has no neighbour in M, delete just that vertex. -/
theorem hole_counterexample_effective {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hH : IsHole G H) (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v) :
    EffectiveAttachments G H :=
  effective_of_protected_counterexample hG hsmall (Or.inl hH) hnd hbad

/-- The connectedness half of claim (1), in cut-connected form.
Retain a nonempty closed part of M and delete the rest of M.
The hole and every neighbour of every retained M vertex survive. -/
theorem hole_counterexample_connected {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hH : IsHole G H)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v) :
    CutConnected G (antineighborhood G H) :=
  connected_of_protected_counterexample hG hsmall (Or.inl hH) hbad

end EvenHoleFreeGraphs
