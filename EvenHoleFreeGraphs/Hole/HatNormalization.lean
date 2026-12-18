module

public import EvenHoleFreeGraphs.Hole.AttachmentData

/-! A normalized hat has no contacts after index one. Used by the dominating-connector
lemmas. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A normalized hat has no contacts after index one. -/
theorem normalized_hat_contact {H : Set V} {n : ℕ} (hn : 4 ≤ n)
    (f : Fin n ↪ V) (hf : Set.range f = H)
    (claims : AttachmentGeometry G H)
    (hhat : TwoBase G H (f ⟨0,by omega⟩) (f ⟨1,by omega⟩))
    {y : V} (hy : y ∈ originalY G H) (i : Fin n) :
    G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 := by
  obtain ⟨a,b,hab⟩ := hy
  have he := claims.hat_base_unique a b _ _ ⟨y,hab⟩ hhat
  have hm : f i ∈ H := by rw [← hf]; exact ⟨i,rfl⟩
  change G.Adj y (f i) ↔ _
  rw [show G.Adj y (f i) ↔ f i ∈ ({a,b} : Set V) from hab.2.2.2.2 _ hm,he]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Fin.val (f.injective h))
    · exact Or.inr (congrArg Fin.val (f.injective h))
  · rintro (h | h)
    · exact Or.inl (congrArg f (Fin.ext h))
    · exact Or.inr (congrArg f (Fin.ext h))

end EvenHoleFreeGraphs
