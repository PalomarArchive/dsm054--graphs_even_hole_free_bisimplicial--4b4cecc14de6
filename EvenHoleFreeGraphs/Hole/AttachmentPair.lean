module

public import EvenHoleFreeGraphs.Hole.AttachmentData

/-! Shared-rim square obstructions for independent attachment pairs. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The attachment partition leaves only the singleton-contact case
when both hats and large attachments are excluded. -/
theorem AttachmentGeometry.leaf_of_attachment {H : Set V}
    (D : AttachmentGeometry G H) {x : V}
    (hx : x ∈ attachments G H) (hxK : x ∉ originalK G H)
    (hxY : x ∉ originalY G H) : ∃ h, LeafAt G H x h := by
  rcases D.classification hx with (h|h)|h
  · exact h
  · exact False.elim (hxY h)
  · exact False.elim (hxK h)

omit [Fintype V] in
/-- Two independent neighbours of an antineighbour of H cannot share
a hole neighbour: those four vertices would form a square. -/
theorem independent_pair_no_shared_base {H : Set V} {a x y h : V}
    (hsq : SquareFree G) (ha : a ∈ antineighborhood G H)
    (hax : G.Adj a x) (hay : G.Adj a y)
    (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hh : h ∈ H) (hxh : G.Adj x h) (hyh : G.Adj y h) : False :=
  hsq a x h y (fun e => ha.1 (e.symm ▸ hh)) hxy
    hax hxh hyh.symm hay.symm (ha.2 h hh) hnxy

omit [Fintype V] in
/-- A pair of hats cannot occur as independent neighbours of a
vertex in M, by their common base. -/
theorem AttachmentGeometry.hats_incompatible {H : Set V}
    (D : AttachmentGeometry G H)
    (hsq : SquareFree G) {a x y : V} (ha : a ∈ antineighborhood G H)
    (hax : G.Adj a x) (hay : G.Adj a y)
    (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hxY : x ∈ originalY G H) (hyY : y ∈ originalY G H) : False := by
  obtain ⟨h,k,hx⟩ := hxY
  obtain ⟨s,t,hy⟩ := hyY
  have he := D.hat_base_unique h k s t ⟨x,hx⟩ ⟨y,hy⟩
  have hmem : h ∈ ({s,t} : Set V) := by
    rw [← he]
    exact Or.inl rfl
  exact independent_pair_no_shared_base hsq ha hax hay hxy hnxy hx.2.1
    ((hx.2.2.2.2 h hx.2.1).2 (Or.inl rfl))
    ((hy.2.2.2.2 h hx.2.1).2 hmem)

omit [Fintype V] in
/-- An independent attachment paired with a K-vertex must be a hat.
This follows from the clique property of K and claim (7). -/
theorem AttachmentGeometry.partner_of_K {H : Set V}
    (D : AttachmentGeometry G H) (hsq : SquareFree G)
    {a x y : V} (ha : a ∈ antineighborhood G H)
    (hax : G.Adj a x) (hay : G.Adj a y)
    (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hxK : x ∈ originalK G H) (hy : y ∈ attachments G H) :
    y ∈ originalY G H := by
  classical
  have hyK : y ∉ originalK G H := fun h => hnxy (D.large_clique hxK h hxy)
  by_contra hyY
  obtain ⟨h,hh⟩ := D.leaf_of_attachment hy hyK hyY
  exact independent_pair_no_shared_base hsq ha hax hay hxy hnxy hh.2.1
    (D.oneBase_sees_large h ⟨y,Or.inl hh⟩ x hxK) ((hh.2.2 h hh.2.1).2 rfl)

end EvenHoleFreeGraphs
