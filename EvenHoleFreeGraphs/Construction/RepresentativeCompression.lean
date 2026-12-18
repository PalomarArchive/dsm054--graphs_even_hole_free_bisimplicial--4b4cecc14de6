module

public import EvenHoleFreeGraphs.Construction.SingleMarker

/-! Extend a retained-vertex embedding by a fresh representative,
for strict cardinality bounds in marker replacement. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u v
variable {X : Type u} [Fintype X] {V : Type v} [Fintype V]
/-- Extend the embedding by an omitted representative. This
embedding is injective independently of its adjacency properties. -/
def representativeEmbedding (e : X ↪ V) (c : V)
    (hc : c ∉ Set.range e) : X ⊕ Unit ↪ V :=
  ⟨fun x => Sum.elim e (fun _ => c) x,by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim (hc ⟨x,h⟩)
    · exact False.elim (hc ⟨y,h.symm⟩)
    · exact congrArg Sum.inr (Subsingleton.elim x y)⟩

end EvenHoleFreeGraphs
