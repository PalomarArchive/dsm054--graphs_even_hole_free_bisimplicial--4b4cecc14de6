module

public import EvenHoleFreeGraphs.Hole.BoundaryOneSide

/-! A common boundary side across all deeper components.
The only global ingredient is domination by a hat--leaf connector. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Region form of hat--leaf connector domination. A connected residual
region contacting a hat and a leaf dominates every residual vertex
missing the hat, once the leaf is included. No particular connector,
pivot, or component has to be chosen in the interface.

Manuscript statement: `lem:dominating-component`.
-/
theorem hat_leaf_region_dominates_off_hat {H U : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (D₀ : HoleCounterexampleData G H)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m)
    {z x : V} (hz : z ∈ originalY G H) (hx : x ∈ originalX G H)
    (hU : CutConnected G U) (hUM : U ⊆ antineighborhood G H)
    (hzU : HasContact G z U) (hxU : HasContact G x U)
    {m : V} (hm : m ∈ antineighborhood G H) (hmz : ¬ G.Adj m z) :
    m ∈ insert x U ∨ HasContact G m (insert x U) := by
  obtain ⟨P,hPI⟩ := exists_inducedPath_through hU hzU hxU
  have hdom := hat_leaf_connector_dominates hG hsmall hH hbad D₀ hz hx P
    (hPI.trans hUM)
  have hmz' : m ≠ z := by
    intro he
    exact Set.disjoint_left.mp originalY_disjoint hm (by rw [he]; exact hz)
  rcases hdom m hm with hP | ⟨v,hv,hmv⟩
  · rcases P.support_endpoint_or_interior hP with he|he|hi
    · exact False.elim (hmz' he)
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr (hPI hi))
  · rcases P.support_endpoint_or_interior hv with he|he|hi
    · exact False.elim (hmz (he ▸ hmv))
    · exact Or.inr ⟨v,Or.inl he,hmv⟩
    · exact Or.inr ⟨v,Or.inr (hPI hi),hmv⟩

omit [Fintype V] in
/-- Localize a global boundary contact only when a local certificate
is needed. The boundary operator itself needs no component index. -/
theorem HatRim.localize_deeper_boundary {H : Set V} (R : HatRim G H)
    {f y k : V} {C : Set V} (E : PivotResidualComponent R f y k C)
    {t : V} (ht : t ∈ R.deeperBoundary y k (deeperResidual G H f y k ∩ C)) :
    ∃ D, DeeperComponent G H f y k D ∧ D ⊆ C ∧
      t ∈ R.deeperBoundary y k D := by
  obtain ⟨d,hd,htd⟩ := ht.1
  obtain ⟨D,hD,hdD⟩ := exists_deeper_component hd.1
  exact ⟨D,hD,hD.subset_pivot_of_contact E ⟨d,hdD,hd.2⟩,
    ⟨⟨d,hdD,htd⟩,ht.2⟩⟩

/-- One endpoint covers the boundary of the entire deeper region.
A connected hat–leaf seed saturates the deeper residual.
The empty boundary is included vacuously.

Manuscript statement: `cor:common-side`.
-/
theorem HatRim.common_deeper_boundary_side_local {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (D₀ : HoleCounterexampleData G H)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m)
    [Fintype (Hᶜ : Set V)] {f y k : V} {C : Set V}
    (E : PivotResidualComponent R f y k C)
    (hodd : Disjoint C (R.leafClass 1))
    (hf : f ∈ antineighborhood G H) (hy : y ∈ originalY G H)
    (hk : k ∈ R.largeClass 1) (hfy : G.Adj f y) (hfk : G.Adj f k) :
    ∃ a ∈ ({y,k} : Set V),
      ∀ t ∈ R.deeperBoundary y k (deeperResidual G H f y k ∩ C), G.Adj t a := by
  classical
  let B := R.deeperBoundary y k (deeperResidual G H f y k ∩ C)
  have hside (t : V) (ht : t ∈ B) : G.Adj t y ∨ G.Adj t k :=
    R.deeper_boundary_sees_side_local E hodd (fun _ h => h.2) ht
  by_contra hn
  have hnoY : ¬ ∀ t ∈ B, G.Adj t y := fun h => hn ⟨y,Or.inl rfl,h⟩
  have hnoK : ¬ ∀ t ∈ B, G.Adj t k := fun h => hn ⟨k,Or.inr rfl,h⟩
  push Not at hnoY hnoK
  obtain ⟨t,htB,hty⟩ := hnoY
  obtain ⟨s,hsB,hsk⟩ := hnoK
  have hsy := (hside s hsB).resolve_right hsk
  have htk := (hside t htB).resolve_left hty
  obtain ⟨Dy,hDy,hDyC,hs⟩ := R.localize_deeper_boundary E hsB
  obtain ⟨Dk,hDk,hDkC,ht⟩ := R.localize_deeper_boundary E htB
  -- The exclusive boundary vertices miss f. Each deeper component
  -- supplies its own even-leaf certificate; they need not coincide.
  obtain ⟨x,hx,hxD⟩ := R.deeper_component_contacts_leaf_local hG hsmall D₀ hbad
    E hodd hDy hDyC hf hy hk hfy hfk
  obtain ⟨x',hx',hx'D⟩ := R.deeper_component_contacts_leaf_local hG hsmall D₀ hbad
    E hodd hDk hDkC hf hy hk hfy hfk
  have hfs := R.exclusive_boundary_misses_pivot hG D₀.claims hDy hf hy hk hfy hfk
    hs hx hxD (Or.inl ⟨hsy,hsk⟩)
  have hft := R.exclusive_boundary_misses_pivot hG D₀.claims hDk hf hy hk hfy hfk
    ht hx' hx'D (Or.inr ⟨htk,hty⟩)
  have hfx : ¬ G.Adj f x := by
    intro h
    exact (R.even_leaf_support_residual hG D₀.claims hy hk hx ⟨h.symm,hf⟩).2.1 hfy
  -- The hat--leaf region dominates all residual vertices missing y.
  have hsM : s ∈ antineighborhood G H := by
    rcases hs.2 with hm|hq
    · exact hm.1
    · exact False.elim (R.odd_leaf_anticomplete hG D₀.claims s hq y (Or.inl hy) hsy)
  let A : Set V := insert s Dy
  let U : Set V := insert x A
  have hA : CutConnected G A := hDy.connected.insert_contact hs.1
  have hAM : A ⊆ antineighborhood G H := by
    rintro v (he|hv)
    · exact he.symm ▸ hsM
    · exact (hDy.subset hv).1.1
  have hyA : HasContact G y A := ⟨s,Or.inl rfl,hsy.symm⟩
  have hxA : HasContact G x A := by
    obtain ⟨w,hw,hxw⟩ := hxD
    exact ⟨w,Or.inr hw,hxw⟩
  -- The seed dominates all of the deeper residual, not just one
  -- neighbour of the opposite boundary vertex.
  let W : Set V := U ∪ deeperResidual G H f y k
  have hW : CutConnected G W := (hA.insert_contact hxA).union_dominated
    (fun d hd => hat_leaf_region_dominates_off_hat hG hsmall hH D₀ hbad hy
      (R.leafClass_subset_X 0 hx.1) hA hAM hyA hxA hd.1.1 hd.1.2.1)
  obtain ⟨d,hd,htd⟩ := htB.1
  have hT : CutConnected G (insert t W) := hW.insert_contact ⟨d,Or.inr hd.1,htd⟩
  apply R.separated_region_one_side hG hy hk hfy hfk hT
  · rintro v (he|((he|(he|hv))|hd'))
    · subst v
      exact ht.2.elim (fun h => Or.inl h.1)
        (fun h => Or.inr (R.leafClass_subset_X 1 h))
    · exact Or.inr (he.symm ▸ R.leafClass_subset_X 0 hx.1)
    · exact Or.inl (he.symm ▸ hsM)
    · exact Or.inl (hDy.subset hv).1.1
    · exact Or.inl hd'.1.1
  · rintro (he|((he|(he|hv))|hd'))
    · exact hty (he ▸ hfy)
    · exact hx.2.1 (he ▸ hfy)
    · exact hsk (he ▸ hfk)
    · exact (hDy.subset hv).1.2.1 hfy
    · exact hd'.1.2.1 hfy
  · rintro v (he|((he|(he|hv))|hd'))
    · exact he.symm ▸ hft
    · exact he.symm ▸ hfx
    · exact he.symm ▸ hfs
    · exact (hDy.subset hv).2
    · exact hd'.2
  · exact ⟨s,Or.inr (Or.inl (Or.inr (Or.inl rfl))),hsy.symm⟩
  · exact ⟨t,Or.inl rfl,htk.symm⟩

end EvenHoleFreeGraphs
