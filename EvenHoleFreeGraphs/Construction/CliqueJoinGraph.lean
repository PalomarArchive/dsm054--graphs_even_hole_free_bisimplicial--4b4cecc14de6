module

public import EvenHoleFreeGraphs.Core.ConstructionPaths

/-! Adds exactly the edges between two disjoint vertex classes `T` and `Z`. This is
the graph used by the clique-interface join. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*}

/-- Add exactly the edges between disjoint classes T and Z. -/
def cliqueJoinGraph (G : SimpleGraph V) (T Z : Set V)
    (hd : Disjoint T Z) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ∈ T ∧ y ∈ Z) ∨ (x ∈ Z ∧ y ∈ T)
  symm := ⟨by
    intro x y h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | h | h
    · exact G.irrefl h
    · exact Set.disjoint_left.mp hd h.1 h.2
    · exact Set.disjoint_left.mp hd h.2 h.1⟩

end EvenHoleFreeGraphs
