module

public import EvenHoleFreeGraphs.Hole.RimParityClasses

/-! Short rim closures, and the common test for paths whose
interiors consist of residual vertices and permitted leaves. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Leaf attachments are not large attachments. -/
theorem originalX_not_K {H : Set V} {x : V} (hx : x ∈ originalX G H) :
    x ∉ originalK G H := by
  intro hk
  obtain ⟨a,ha⟩ := hx
  have hs : supportIn G H x ⊆ ({a} : Set V) :=
    fun t ht => (ha.2.2 t ht.2).1 ht.1
  have h := Set.ncard_le_ncard hs
  rw [Set.ncard_singleton] at h
  have h' := originalK_card hk
  omega

omit [Fintype V] in
/-- Leaf attachments are not hat attachments. -/
theorem originalX_not_Y {H : Set V} {x : V} (hx : x ∈ originalX G H) :
    x ∉ originalY G H := by
  intro hy
  obtain ⟨a,ha⟩ := hx
  obtain ⟨s,t,_,hs,ht,hst,hcontacts⟩ := hy
  have he := (ha.2.2 s hs).1 ((hcontacts s hs).2 (Or.inl rfl))
  have he' := (ha.2.2 t ht).1 ((hcontacts t ht).2 (Or.inr rfl))
  exact hst.ne (he.trans he'.symm)

omit [Fintype V] in
/-- Each leaf class lies in the leaf attachments. -/
theorem HatRim.leafClass_subset_X {H : Set V} (R : HatRim G H) (ε : ℕ) :
    R.leafClass ε ⊆ originalX G H := by
  rintro x ⟨i,hi,_⟩
  exact ⟨R.f i,hi⟩

omit [Fintype V] in
/-- Two leaves in opposite classes have a three-edge rim closure.

Three-edge route in (R5).

Manuscript proof: `lem:rim-parity-table`.
-/
theorem HatRim.opposite_leaf_route {H : Set V} (R : HatRim G H)
    (c : AttachmentGeometry G H) {x y : V}
    (hx : x ∈ R.leafClass 0) (hy : y ∈ R.leafClass 1) :
    Nonempty (RimRoute R x y ∅ 1) := by
  obtain ⟨i,hi,hpi⟩ := hx
  obtain ⟨j,hj,hpj⟩ := hy
  have hn := R.hn
  have hi2 := R.leaf_index_ge_two c hi
  have hj2 := R.leaf_index_ge_two c hj
  have hib := i.isLt
  have hjb := j.isLt
  have hne : i≠j := fun he => by rw [he] at hpi; omega
  have h := R.leaf_indices_adjacent c hi hj hne
  have hcontact (z : V) (k : Fin R.n) (hz : LeafAt G H z (R.f k))
      (t : ℕ) (ht : t < R.n) :
      G.Adj z (arcVertex (by omega : 0 < R.n) R.f t) ↔ t=k.val := by
    let q : Fin R.n := ⟨t,ht⟩
    change G.Adj z (arcVertex _ R.f q.val) ↔ _
    rw [arcVertex_fin, hz.2.2 _ (by
      have hr : R.f q ∈ Set.range R.f := ⟨q,rfl⟩
      rwa [R.range_eq] at hr)]
    exact ⟨fun he => congrArg Fin.val (R.f.injective he),
      fun he => congrArg R.f (Fin.ext he)⟩
  rcases h with h|h
  · refine ⟨⟨i.val,j.val,by omega,hjb.le,by omega,false,?_,?_,?_,by omega⟩⟩
    · intro t ht htl
      exact hcontact x i hi t (by omega)
    · intro t ht htl
      exact hcontact y j hj t (by omega)
    · simp
  · refine ⟨⟨j.val,i.val,by omega,hib.le,by omega,true,?_,?_,?_,by omega⟩⟩
    · intro t ht htl
      exact hcontact x i hi t (by omega)
    · intro t ht htl
      exact hcontact y j hj t (by omega)
    · simp

omit [Fintype V] in
/-- The odd leaf class misses hats and the opposite leaf class. -/
theorem HatRim.odd_leaf_anticomplete {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H) :
    Anticomplete G (R.leafClass 1) (originalY G H ∪ R.leafClass 0) := by
  intro x hx y hy h
  rcases hy with hy|hy
  · obtain ⟨C⟩ := R.leafClass_route hG c hy hx
    exact C.nonadjacent_of_odd hG (originalY_attachment hy).1
      (originalX_attachment (R.leafClass_subset_X 1 hx)).1 h.symm
  · obtain ⟨C⟩ := R.opposite_leaf_route c hy hx
    exact C.nonadjacent_of_odd hG
      (originalX_attachment (R.leafClass_subset_X 0 hy)).1
      (originalX_attachment (R.leafClass_subset_X 1 hx)).1 h.symm

omit [Fintype V] in
/-- A path whose interior consists only of residual vertices and leaves
with bases in the avoidance set is anticomplete to the allowed rim.
All three exterior join tests use this single observation. -/
theorem exterior_interior_separated {H A : Set V} {x y : V}
    (P : InducedPath G x y)
    (hP : ∀ z ∈ P.interior, z ∈ antineighborhood G H ∨
      ∃ a ∈ A, LeafAt G H z a) :
    Disjoint P.interior H ∧ Anticomplete G P.interior (H\A) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro z hz hh
    rcases hP z hz with hm|⟨a,ha,hz'⟩
    · exact hm.1 hh
    · exact hz'.1 hh
  · intro z hz t ht h
    rcases hP z hz with hm|⟨a,ha,hz'⟩
    · exact hm.2 t ht.1 h
    · exact ht.2 (((hz'.2.2 t ht.1).1 h).symm ▸ ha)

/-- Use a certified route for paths through residual vertices and
leaves based in its avoidance set.

Shared route application in (R1)--(R3).

Manuscript proof: `lem:rim-parity-table`.
-/
theorem RimRoute.parity_of_residual_or_leaves {H A : Set V} {R : HatRim G H}
    {x y : V} {ε : ℕ} (C : RimRoute R x y A ε)
    (hG : EvenHoleFree G) (hx : x ∉ H) (hy : y ∉ H)
    (hne : x≠y) (hno : ¬ G.Adj x y)
    (P : InducedPath G x y)
    (hP : ∀ z ∈ P.interior, z ∈ antineighborhood G H ∨
      ∃ a ∈ A, LeafAt G H z a) : P.length%2≠ε := by
  obtain ⟨hd,ha⟩ := exterior_interior_separated P hP
  exact C.exterior_parity hG hx hy hne hno P hd ha

/-- Reverse the exact route certificate, without changing the
avoidance set, arc or parity. -/
def RimRoute.reverse {H A : Set V} {R : HatRim G H}
    {x y : V} {ε : ℕ} (C : RimRoute R x y A ε) :
    RimRoute R y x A ε :=
  ⟨C.l,C.r,C.ordered,C.bounded,C.span,!C.rev,
    fun i hi hj => by
      have h := C.rightContact i hi hj
      cases hv : C.rev <;> simpa [hv] using h,
    fun i hi hj => by
      have h := C.leftContact i hi hj
      cases hv : C.rev <;> simpa [hv] using h,
    C.misses,C.parity⟩

end EvenHoleFreeGraphs
