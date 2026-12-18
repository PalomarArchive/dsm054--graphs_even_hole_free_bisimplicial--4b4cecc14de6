module

public import EvenHoleFreeGraphs.Hole.ShortRimRoutes
public import EvenHoleFreeGraphs.Core.InducedPathLift
public import EvenHoleFreeGraphs.Construction.CliqueJoin

/-! Complete the Y--K⁻ join on the exterior of the protecting hole.
The three required parities are proved in `G` and then
transported to the induced exterior, so all omitted rim closures
remain available as certificates. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every exterior vertex is residual or an attachment. -/
theorem exterior_mem_residual_or_attachment {H : Set V} {x : V}
    (hx : x ∉ H) : x ∈ antineighborhood G H ∨ x ∈ attachments G H := by
  classical
  by_cases h : ∃ t ∈ H, G.Adj x t
  · exact Or.inr ⟨hx,h⟩
  · exact Or.inl ⟨hx,fun t ht hxt => h ⟨t,ht,hxt⟩⟩

/-- All exterior join parities, before restriction.

Row (R2).

Manuscript statement: `lem:rim-parity-table`.
-/
theorem HatRim.exterior_large_hat_parity {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) {b y : V} {ε : ℕ}
    (hb : b ∈ R.largeClass ε) (hy : y ∈ originalY G H)
    (hno : ¬ G.Adj b y) (P : InducedPath G b y)
    (hP : P.interior ⊆ antineighborhood G H ∪ originalX G H) :
    P.length%2≠ε := by
  obtain ⟨C⟩ := hb.2 y hy
  have hne : b≠y := fun he => originalY_not_K hy (he ▸ hb.1)
  apply C.reverse.parity_of_residual_or_leaves hG
    (originalK_attachment hb.1).1 (originalY_attachment hy).1 hne hno P
  intro z hz
  rcases hP hz with hm|hx
  · exact Or.inl hm
  · obtain ⟨a,ha⟩ := hx
    exact Or.inr ⟨a,⟨z,ha⟩,ha⟩

/-- The common hat endpoint gives an even rim closure avoiding all
leaf bases, hence an odd exterior path.

Row (R1).

Manuscript statement: `lem:rim-parity-table`.
-/
theorem HatRim.exterior_hats_odd {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {y z : V} (hy : y ∈ originalY G H) (hz : z ∈ originalY G H)
    (hne : y≠z) (hno : ¬ G.Adj y z)
    (P : InducedPath G y z)
    (hP : P.interior ⊆ antineighborhood G H ∪ originalX G H) :
    P.length%2=1 := by
  let i : Fin R.n := ⟨0,by have := R.hn; omega⟩
  have hiH : R.f i ∈ H := R.mem_of_range ⟨i,rfl⟩
  have hi : R.f i ∉ leafBases G H := by
    rintro ⟨x,hx⟩
    have h := R.leaf_index_ge_two c hx
    change 2 ≤ 0 at h
    omega
  obtain ⟨C⟩ := R.common_contact_route hiH hi
    ((normalized_hat_contact R.hn R.f R.range_eq c R.hat hy i).2 (Or.inl rfl))
    ((normalized_hat_contact R.hn R.f R.range_eq c R.hat hz i).2 (Or.inl rfl))
  have h := C.parity_of_residual_or_leaves hG
    (originalY_attachment hy).1 (originalY_attachment hz).1 hne hno P
    (by
      intro x hx
      rcases hP hx with hm|hl
      · exact Or.inl hm
      · obtain ⟨a,ha⟩ := hl
        exact Or.inr ⟨a,⟨x,ha⟩,ha⟩)
  omega

/-- The partition on the exterior subtype is precisely the one in
the clique-join lemma. -/
theorem HatRim.exteriorJoin_data {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] :
    CliqueJoinData (G.induce Hᶜ)
      (Subtype.val ⁻¹' (antineighborhood G H ∪ originalX G H))
      (Subtype.val ⁻¹' R.largeClass 0)
      (Subtype.val ⁻¹' R.largeClass 1)
      (Subtype.val ⁻¹' originalY G H) := by
  have hK := R.largeClass_union hG D.claims
  have hdis := R.largeClass_disjoint hG D
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rcases exterior_mem_residual_or_attachment x.property with hm|ha
    · exact Or.inl (Or.inl hm)
    · rcases D.claims.classification ha with (hx|hy)|hk
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (Or.inr (Or.inr hy))
      · rw [← hK] at hk
        exact hk.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
  · apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hm|hx
    · rcases hy with (hs|ht)|hz
      · exact Set.disjoint_left.mp originalK_disjoint hm hs.1
      · exact Set.disjoint_left.mp originalK_disjoint hm ht.1
      · exact Set.disjoint_left.mp originalY_disjoint hm hz
    · rcases hy with (hs|ht)|hz
      · exact originalX_not_K hx hs.1
      · exact originalX_not_K hx ht.1
      · exact originalX_not_Y hx hz
  · exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp hdis hx hy)
  · exact Set.disjoint_left.mpr (fun x hx hy => originalY_not_K hy hx.1)
  · exact Set.disjoint_left.mpr (fun x hx hy => originalY_not_K hy hx.1)
  · intro x hx y hy hne
    have hxK : (x:V) ∈ originalK G H := hx.elim (fun h => h.1) (fun h => h.1)
    have hyK : (y:V) ∈ originalK G H := hy.elim (fun h => h.1) (fun h => h.1)
    exact D.claims.large_clique hxK hyK (fun he => hne (Subtype.ext he))
  · intro x hx y hy
    exact R.largeClass_one_anticomplete hG x hx y hy

/-- The three path tests on the exterior subtype follow from
certified rim closures in `G`. -/
theorem HatRim.exteriorJoin_parity {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] :
    CliqueJoinParity (G.induce Hᶜ)
      (Subtype.val ⁻¹' (antineighborhood G H ∪ originalX G H))
      (Subtype.val ⁻¹' R.largeClass 0)
      (Subtype.val ⁻¹' R.largeClass 1)
      (Subtype.val ⁻¹' originalY G H) := by
  have lift {x y : (Hᶜ : Set V)} (P : InducedPath (G.induce Hᶜ) x y)
      (hP : P.interior ⊆ Subtype.val ⁻¹' (antineighborhood G H ∪ originalX G H)) :
      P.liftInduced.interior ⊆ antineighborhood G H ∪ originalX G H := by
    intro z hz
    rw [P.liftInduced_interior] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact hP hw
  refine ⟨?_,?_,?_⟩
  · intro t ht z hz P hP
    have hn : ¬ G.Adj (t:V) (z:V) :=
      R.largeClass_one_anticomplete hG _ ht _ hz
    have h := R.exterior_large_hat_parity hG ht hz hn P.liftInduced (lift P hP)
    change P.length%2≠1 at h
    omega
  · intro z hz z' hz' hne hn P hP
    exact R.exterior_hats_odd hG D.claims hz hz'
      (fun he => hne (Subtype.ext he)) hn P.liftInduced (lift P hP)
  · intro s hs z hz hn P hP
    have h := R.exterior_large_hat_parity hG hs hz hn P.liftInduced (lift P hP)
    change P.length%2≠0 at h
    omega

/-- The first completion is an EHF graph on the exterior.

Manuscript proof: `lem:completed-hole`.
-/
theorem HatRim.exteriorJoin_evenHoleFree {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] :
    EvenHoleFree (cliqueJoinGraph (G.induce Hᶜ)
      (Subtype.val ⁻¹' R.largeClass 1)
      (Subtype.val ⁻¹' originalY G H) (R.exteriorJoin_data hG D).TZ) :=
  cliqueJoin_evenHoleFree (evenHoleFree_induce hG Hᶜ)
    (R.exteriorJoin_data hG D) (R.exteriorJoin_parity hG D)

end EvenHoleFreeGraphs
