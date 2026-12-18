module

public import EvenHoleFreeGraphs.Connectors.ContactParity
public import EvenHoleFreeGraphs.Hole.AttachmentData

/-! The attachment partition by the number of rim neighbours.
Only two-contact adjacency is needed. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The cardinality of an indexed hole is its length. -/
theorem indexed_hole_card {n : ℕ} (f : Fin n ↪ V) :
    (Set.range f).ncard = n := by
  rw [Set.ncard_range_of_injective f.injective]
  simp

/-- A subset of at least three vertices contains a distinct triple. -/
theorem exists_three_of_ncard {S : Set V} (h : 3 ≤ S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := (Set.two_lt_ncard (Set.toFinite S)).mp h
  exact ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩

/-- Every attachment is a leaf, a hat, or has at least three
rim neighbours. Only the two-contact case needs hole geometry. -/
theorem attachment_classification_of_evenHoleFree {H : Set V}
    (hG : EvenHoleFree G) (hH : IsHole G H) : AttachmentClassification G H := by
  classical
  intro v hv
  let S := supportIn G H v
  have hS : S.Nonempty := by
    obtain ⟨x,hx,hvx⟩ := hv.2
    exact ⟨x,hvx,hx⟩
  have hpos : 0 < S.ncard := hS.ncard_pos
  by_cases h1 : S.ncard = 1
  · obtain ⟨x,he⟩ := Set.ncard_eq_one.mp h1
    have hx : x ∈ S := by rw [he]; simp
    have hcontact (t : V) (ht : t ∈ H) : G.Adj v t ↔ t = x := by
      have h : G.Adj v t ↔ t ∈ S := ⟨fun h => ⟨h,ht⟩,fun h => h.1⟩
      rwa [he] at h
    exact Or.inl (Or.inl ⟨x,hv.1,hx.2,hcontact⟩)
  by_cases h2 : S.ncard = 2
  · obtain ⟨x,y,hxy,he⟩ := Set.ncard_eq_two.mp h2
    have hx : x ∈ S := by rw [he]; simp
    have hy : y ∈ S := by rw [he]; simp
    have hcontact (t : V) (ht : t ∈ H) : G.Adj v t ↔ t = x ∨ t = y := by
      have h : G.Adj v t ↔ t ∈ S := ⟨fun h => ⟨h,ht⟩,fun h => h.1⟩
      rw [he] at h
      exact h
    exact Or.inl (Or.inr ⟨x,y,hv.1,hx.2,hy.2,
      two_contacts_adjacent hG hH hv.1 hx.2 hy.2 hxy hcontact,hcontact⟩)
  exact Or.inr ⟨hv.1, by
    change 3 ≤ S.ncard
    omega⟩

end EvenHoleFreeGraphs
