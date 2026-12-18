module

public import EvenHoleFreeGraphs.Defs

/-! An attachment of a hole is a vertex outside it with a neighbour on it. An
attachment is effective when it has a neighbour in the antineighbourhood of the
hole. Used by the attachment-data, local-protection and descent steps. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- An attachment is a vertex outside the hole with some hole neighbour. -/
def attachments (G : SimpleGraph V) (H : Set V) : Set V :=
  {v | v ∉ H ∧ ∃ h ∈ H, G.Adj v h}

/-- Effective attachments: every attachment of `H` has a neighbour in the
antineighbourhood of `H`. -/
def EffectiveAttachments (G : SimpleGraph V) (H : Set V) : Prop :=
  ∀ v ∈ attachments G H, ∃ m ∈ antineighborhood G H, G.Adj v m

omit [Fintype V] in
/-- A neighbour of a residual vertex that is not residual is an
attachment to the original protector. -/
theorem attachment_of_residual_neighbor {Q : Set V} {m t : V}
    (hm : m ∈ antineighborhood G Q) (hmt : G.Adj m t)
    (ht : t ∉ antineighborhood G Q) : t ∈ attachments G Q := by
  classical
  refine ⟨fun h => hm.2 t h hmt,?_⟩
  by_contra hn
  exact ht ⟨fun h => hm.2 t h hmt,fun q hq ha => hn ⟨q,hq,ha⟩⟩

end EvenHoleFreeGraphs
