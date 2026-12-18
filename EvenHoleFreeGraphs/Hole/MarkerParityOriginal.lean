module

public import EvenHoleFreeGraphs.Hole.ShortRimRoutes
public import EvenHoleFreeGraphs.Construction.JoinPathTransfer

/-! Parity lemmas for paths used by the marker tests.
Common-base closures are handled uniformly, even when other hats
occur in the exterior path. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A hat attachment `y` does not see the leaf base `a` of a leaf `x`. -/
theorem AttachmentGeometry.hat_misses_leaf_base {H : Set V}
    (c : AttachmentGeometry G H) {x y a : V}
    (hx : LeafAt G H x a) (hy : y ∈ originalY G H) :
    ¬ G.Adj y a := by
  obtain ⟨s,t,hy⟩ := hy
  have h := c.hat_base_not_oneBase s t ⟨y,hy⟩
  have hbase : OneBase G H a := ⟨x,Or.inl hx⟩
  intro hadj
  rcases (hy.2.2.2.2 a hx.2.1).1 hadj with he|he
  · exact h.1 (he ▸ hbase)
  · exact h.2 (he ▸ hbase)

omit [Fintype V] in
/-- Close a leaf-to-leaf or leaf-to-large path through the common
leaf base. Opposite-class leaves, hats and residual vertices
all miss that base.

Row (R4).

Manuscript statement: `lem:rim-parity-table`.
-/
theorem HatRim.leaf_common_closure_odd {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {ε δ : ℕ} (hεδ : ε≠δ) {x y : V}
    (hx : x ∈ R.leafClass ε) (hy : y ∈ R.leafClass ε ∪ originalK G H)
    (P : InducedPath G x y) (hp : 1 ≤ P.length)
    (hP : P.interior ⊆ antineighborhood G H ∪ originalY G H ∪ R.leafClass δ) :
    P.length%2=1 := by
  obtain ⟨i,hi,hpi⟩ := hx
  have hia : G.Adj x (R.f i) := (hi.2.2 _ hi.2.1).2 rfl
  have hya : G.Adj y (R.f i) := by
    rcases hy with ⟨j,hj,hpj⟩|hk
    · have he := R.leafClass_same_base c hi hj hpi hpj
      exact he.symm ▸ (hj.2.2 _ hj.2.1).2 rfl
    · exact c.oneBase_sees_large _ ⟨x,Or.inl hi⟩ y hk
  have hmem (z : V) (hz : z ∈ P.interior) : z ∉ H := by
    rcases hP hz with (hm|hy')|hx'
    · exact hm.1
    · exact (originalY_attachment hy').1
    · exact (originalX_attachment (R.leafClass_subset_X δ hx')).1
  have hmiss (z : V) (hz : z ∈ P.interior) : ¬ G.Adj z (R.f i) := by
    rcases hP hz with (hm|hy')|⟨j,hj,hpj⟩
    · exact hm.2 _ hi.2.1
    · exact c.hat_misses_leaf_base hi hy'
    · intro ha
      have he := R.f.injective ((hj.2.2 _ hi.2.1).1 ha)
      rw [he] at hpi
      exact hεδ (hpi.symm.trans hpj)
  exact inducedPath_sector_odd hG P hp hia hya.symm
    (fun hz => hmem _ hz hi.2.1) (fun z hz h => hmiss z hz h.symm)

/-- Hat-to-leaf paths through M and the opposite leaf class have
parity opposite to their rim route.

Row (R3).

Manuscript statement: `lem:rim-parity-table`.
-/
theorem HatRim.hat_leaf_exterior_parity {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {ε : ℕ} {y x : V} (hy : y ∈ originalY G H) (hx : x ∈ R.leafClass ε)
    (hno : ¬ G.Adj y x) (P : InducedPath G y x)
    (hP : P.interior ⊆ antineighborhood G H ∪ R.leafClass (1-ε)) :
    P.length%2≠ε := by
  obtain ⟨C⟩ := R.leafClass_route hG c hy hx
  have hxX := R.leafClass_subset_X ε hx
  have hne : y≠x := fun h => originalX_not_Y hxX (h ▸ hy)
  apply C.parity_of_residual_or_leaves hG (originalY_attachment hy).1
    (originalX_attachment hxX).1 hne hno P
  intro z hz
  rcases hP hz with hm|hz'
  · exact Or.inl hm
  · obtain ⟨i,hi,hpi⟩ := hz'
    exact Or.inr ⟨R.f i,⟨z,⟨i,hi,hpi⟩,hi⟩,hi⟩

omit [Fintype V] in
/-- The opposite-leaf connector through M is even.

Row (R5).

Manuscript statement: `lem:rim-parity-table`.
-/
theorem HatRim.opposite_leaf_connector_even {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {x y : V} (hx : x ∈ R.leafClass 0) (hy : y ∈ R.leafClass 1)
    (P : InducedPath G x y) (hp : 1 ≤ P.length)
    (hP : P.interior ⊆ antineighborhood G H) : P.length%2=0 := by
  obtain ⟨C⟩ := R.opposite_leaf_route c hx hy
  have h := C.connector_parity hG
    (originalX_attachment (R.leafClass_subset_X 0 hx)).1
    (originalX_attachment (R.leafClass_subset_X 1 hy)).1 P hp hP
  omega

/-- An odd-class leaf connector from a hat through M is even.
The endpoints miss each other before and after the exterior join. -/
theorem HatRim.hat_odd_leaf_connector_even {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {y x : V} (hy : y ∈ originalY G H) (hx : x ∈ R.leafClass 1)
    (P : InducedPath G y x) (_hp : 1 ≤ P.length)
    (hP : P.interior ⊆ antineighborhood G H) : P.length%2=0 := by
  have hno : ¬ G.Adj y x := fun h =>
    R.odd_leaf_anticomplete hG c x hx y (Or.inl hy) h.symm
  have h := R.hat_leaf_exterior_parity hG c hy hx hno P
    (fun z hz => Or.inl (hP hz))
  omega

end EvenHoleFreeGraphs
