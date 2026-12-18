module

public import EvenHoleFreeGraphs.Hole.GoodFamily

/-! Reference endpoints for all nonuniversal hats.
The same fixed-tail context handles a reference leaf and, when
there are no leaves, a reference in K⁻. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A hat attachment `y` sees the hat rim vertex `f 1` when `b` is true and `f 0` when `b` is false. -/
theorem HatRim.hat_common_contact {H : Set V} (R : HatRim G H)
    (c : AttachmentGeometry G H) {y : V} (hy : y ∈ originalY G H)
    (b : Bool) : G.Adj y (R.f (if b then ⟨1,by have := R.hn; omega⟩
      else ⟨0,by have := R.hn; omega⟩)) := by
  cases b
  · exact (normalized_hat_contact R.hn R.f R.range_eq c R.hat hy _).2 (Or.inl rfl)
  · exact (normalized_hat_contact R.hn R.f R.range_eq c R.hat hy _).2 (Or.inr rfl)

end EvenHoleFreeGraphs
