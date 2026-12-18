module

public import EvenHoleFreeGraphs.Edge.SeparatorShortening
public import EvenHoleFreeGraphs.Induction.JoinRestriction
public import EvenHoleFreeGraphs.Connectors.CliqueContactCover

/-! The finish of the protected-edge argument. Choose the covering vertex first,
then the retained side. The separator data are symmetric in `x` and `y`, so the
finish applies again after exchanging the two protectors; the conclusion is
`edgeConclusion_of_smaller`. The shared restriction-join restoration theorem
supplies the final restoration. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Residual vertices outside the cut that have contacts with both the two-sided boundary and the common family. -/
def separatorCoverFamily (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Set V :=
  {v | v ∈ edgeResidual G x y \ separatorCut G x y c m E F ∧
    HasContact G v (separatorTwoSided G x y c m E F) ∧
    HasContact G v (edgeCommon G x y)}

omit [Fintype V] in
/-- The two-sided boundary is symmetric in `x` and `y`, with the components swapped. -/
theorem separatorTwoSided_symm {x y c m : V} {E F : Set V} :
    separatorTwoSided G x y c m E F = separatorTwoSided G y x c m F E := by
  unfold separatorTwoSided
  rw [separatorBoundary_symm (G:=G) x y c m]
  ext z
  simp only [Set.mem_ofPred_eq]
  tauto

omit [Fintype V] in
/-- The retained side is symmetric in `x` and `y`. -/
theorem separatorSide_symm {x y c m : V} {E F : Set V} :
    separatorSide G x y c m E F = separatorSide G y x c m E F := by
  unfold separatorSide separatorOneSided
  rw [separatorBoundary_symm (G:=G) x y c m]

omit [Fintype V] in
/-- The separator cut is symmetric in `x` and `y`, with the components swapped. -/
theorem separatorCut_symm {x y c m : V} {E F : Set V} :
    separatorCut G x y c m E F = separatorCut G y x c m F E := by
  unfold separatorCut
  rw [edgeResidual_symm (G:=G) x y,separatorTwoSided_symm]

omit [Fintype V] in
/-- The cover family is symmetric in `x` and `y`, with the components swapped. -/
theorem separatorCoverFamily_symm {x y c m : V} {E F : Set V} :
    separatorCoverFamily G x y c m E F = separatorCoverFamily G y x c m F E := by
  unfold separatorCoverFamily
  rw [edgeResidual_symm (G:=G) x y,separatorCut_symm,separatorTwoSided_symm,edgeCommon_symm (G:=G) x y]

/-- Once the retained side contains a vertex outside the closed
neighbourhood of the covering vertex, the completed graph yields
the contradiction by shortening and the safe join reduction.

Manuscript proof: `thm:edge-induction`.
-/
theorem SeparatorPivot.finish_right {x y c m p q : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ v ∈ edgeResidual G x y, ¬ Bisimplicial G v)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hC : G.IsClique (edgeCommon G x y))
    (B : SeparatorSplit G x y c m E F) (K : SeparatorCutData G x y c m E F)
    (hp : p ∈ separatorTwoSided G x y c m E F)
    (hcover : ∀ v ∈ separatorCoverFamily G x y c m E F, G.Adj v p)
    (hq : q ∈ separatorSide G x y c m F E ∩ edgeResidual G x y)
    (hqn : q ∉ closedNeighborhood G p) : False := by
  classical
  let R := separatorSide G x y c m F E
  let S := supportIn G (edgeResidual G x y) c
  let T := separatorTwoSided G x y c m E F
  let Z := separatorRetainedZ G x y c m E F
  let U := R ∪ (S ∪ T) ∪ Z
  let : Fintype U := Fintype.ofFinite U
  have hTsub : T ⊆ edgeResidual G x y := fun _ h => h.1.1.2
  have hZout (z : V) (hz : z ∈ Z) : z ∉ edgeJoinOld G x y := separatorRetainedZ_outside hz
  have hTZ : Anticomplete G T Z := by
    intro t ht z hz
    rcases hz with hz|hz
    · exact fun h => (edgeResidual_data (hTsub ht)).2.2.2 (hz ▸ h)
    · exact P.two_sided_misses_common D hG hsmall hHole hbad hA hB hC B t ht z hz.1
  have hd : Disjoint T Z := Set.disjoint_left.mpr
    (fun z ht hz => hZout z hz (Or.inl (hTsub ht)))
  have hST : Disjoint S T := Set.disjoint_left.mpr (fun _ hs ht => ht.1.2 hs)
  have hSZ : Disjoint S Z := Set.disjoint_left.mpr
    (fun z hs hz => hZout z hz (Or.inl hs.2))
  have hR : Disjoint R (S ∪ T ∪ Z) := by
    apply Set.disjoint_left.mpr
    intro z hz h
    rcases h with h|h
    · exact Set.disjoint_left.mp K.rightDisjoint h hz
    · exact hZout z h (K.rightSubset hz)
  let J := joinRestriction G U T Z hd
  have hJ : EvenHoleFree J := by
    apply joinRestriction_evenHoleFree hG _ hR hST hSZ hd K.clique hTZ
      (P.shortening_parity D hG hsmall hHole hbad hA hC B K hTZ)
    intro z hz
    rcases hz with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr h))
  have hRM (v : V) (hv : v ∈ R) (hvy : ¬ G.Adj v y) :
      v ∈ edgeResidual G x y := by
    rcases K.rightSubset hv with hm|ha|hb
    · exact hm
    · exact False.elim (Set.disjoint_left.mp K.separated.1 (K.leftTerminal ha) hv)
    · exact False.elim (hvy hb.2.1)
  have hfull (v : V) (hvR : v ∈ R) (_ : ¬ G.Adj v p)
      (hvy : ¬ G.Adj v y) : G.neighborSet v ⊆ U := by
    have hvM := hRM v hvR hvy
    intro z hz
    have hzxy : z ∉ ({x,y} : Set V) := fun h => hvM.2 z h hz
    have hlift (h : z ∈ edgeJoinOld G x y) : z ∈ U := by
      rcases K.cover h with h|h|h
      · exact Or.inl (Or.inr h)
      · exact False.elim (K.separated.2 z h v hvR hz.symm)
      · exact Or.inl (Or.inl h)
    rcases edge_exterior_cases hzxy with hm|ha|hb|hc
    · exact hlift (Or.inl hm)
    · exact hlift (Or.inr (Or.inl ha))
    · exact hlift (Or.inr (Or.inr hb))
    · exact Or.inr (Or.inr ⟨hc,v,⟨hvR,hvM⟩,hz.symm⟩)
  have hsafe (v : V) (hvR : v ∈ R) (hvp : ¬ G.Adj v p)
      (hvy : ¬ G.Adj v y) : ¬ (HasContact G v T ∧ HasContact G v Z) := by
    rintro ⟨ht,z,hz,hvz⟩
    rcases hz with he|he
    · exact hvy (he ▸ hvz)
    · have hvK : v ∉ separatorCut G x y c m E F := fun h =>
        Set.disjoint_left.mp K.rightDisjoint h hvR
      exact hvp (hcover v ⟨⟨hRM v hvR hvy,hvK⟩,ht,z,he.1,hvz⟩)
  have hxU : x ∉ U := by
    rintro ((h|h)|h)
    · exact (edgeJoinOld_avoids (K.rightSubset h)).1 (Or.inl rfl)
    · exact (edgeResidual_data (K.cutResidual h)).1 rfl
    · rcases h with h|h
      · exact D.edge.ne h
      · exact h.1.1 (Or.inl rfl)
  have hU : U ⊆ R ∪ (S ∪ (T ∪ Z)) := by
    intro z hz
    rcases hz with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr h))
  have hnd : ∃ q ∈ U ∩ R, ¬ G.Adj q p ∧ ¬ G.Adj q y :=
    ⟨q,⟨Or.inl (Or.inl hq.1),hq.1⟩,fun h => hqn (Or.inr h.symm),
      (edgeResidual_data hq.2).2.2.2⟩
  obtain ⟨v,hvR,hvp,hvy,hgood⟩ := exists_bisimplicial_of_safe_join
    hsmall hJ ⟨x,hxU⟩ hU
    (Set.disjoint_left.mpr (fun z hz h =>
      Set.disjoint_left.mp hR hz (h.elim (fun ht => Or.inl (Or.inr ht)) Or.inr)))
    K.clique hp (show y ∈ Z from Or.inl rfl)
    (Or.inl (Or.inr (Or.inr hp))) (Or.inr (Or.inl rfl)) hnd hfull hsafe
  exact hbad v (hRM v hvR hvy) hgood

/-- Choose a covering vertex before selecting the retained side.
The same oriented finish applies after exchanging the protectors.

Manuscript proof: `thm:edge-induction`.
-/
theorem SeparatorPivot.finish {x y c m : V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ v ∈ edgeResidual G x y, ¬ Bisimplicial G v)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hC : G.IsClique (edgeCommon G x y)) : False := by
  classical
  obtain ⟨E,F,B⟩ := P.exists_split D hG hsmall hHole hA hB hC hbad
  have K := P.cut_data D hG hsmall hHole hbad hC B
  let T := separatorTwoSided G x y c m E F
  have hTC := P.two_sided_misses_common D hG hsmall hHole hbad hA hB hC B
  let U := separatorCoverFamily G x y c m E F
  have hTM : T ⊆ edgeResidual G x y := fun _ h => h.1.1.2
  have hUM : U ⊆ edgeResidual G x y := fun _ h => h.1.1
  have hMC : Disjoint (edgeResidual G x y) (edgeCommon G x y) :=
    Set.disjoint_left.mpr (fun _ hm hc =>
      attachment_outside_residual (edgeCommon_attachment hc) hm)
  obtain ⟨p,hp,hcover⟩ := clique_contact_cover_of_clique (K:=T) (F:=U)
    (squareFree_of_evenHoleFree hG) (hG 3 (by decide))
    (Set.disjoint_left.mpr (fun _ ht hc => Set.disjoint_left.mp hMC (hTM ht) hc))
    (Set.disjoint_left.mpr (fun _ hu ht => hu.1.2 (Or.inr ht)))
    (Set.disjoint_left.mpr (fun _ hu hc => Set.disjoint_left.mp hMC (hUM hu) hc))
    hTC (B.two_sided_clique hG) (P.two_sided_nonempty D hG hsmall hbad K)
    hC (fun z hz u hu v hv hne =>
      D.common_support_clique hG hsmall hHole hbad hz
        ⟨hu.1,hUM hu.2⟩ ⟨hv.1,hUM hv.2⟩ hne)
    (fun _ h => h.2.1) (fun _ h => h.2.2)
  have hpn := D.no_universal_residual hG hsmall hHole hbad
  have hex : ∃ q ∈ edgeResidual G x y, q ∉ closedNeighborhood G p := by
    by_contra hn
    apply hpn
    refine ⟨p,hp.1.1.2,?_⟩
    intro q hq hne
    by_contra h
    exact hn ⟨q,hq,fun h' => h'.elim hne h⟩
  obtain ⟨q,hq,hqn⟩ := hex
  rcases K.cover (Or.inl hq) with h|h|h
  · exact False.elim (hqn (Or.inr (K.clique (Or.inr hp) h
      (fun he => hqn (Or.inl he.symm)))))
  · have eq := edgeResidual_symm (G:=G) x y
    have hc' : (G.IsClique (edgeCommon G y x)) := edgeCommon_symm (G:=G) x y ▸ hC
    have hbad' : ∀ v ∈ edgeResidual G y x, ¬ Bisimplicial G v :=
      fun v hv => hbad v (eq.symm ▸ hv)
    have K' := P.symm_protector.cut_data D.symm_data hG hsmall hHole hbad' hc' B.symm_protector
    exact P.symm_protector.finish_right D.symm_data hG hsmall hHole hbad' hB hA hc'
      B.symm_protector K' ((separatorTwoSided_symm (G:=G) (x:=x) (y:=y) (c:=c) (m:=m) (E:=E) (F:=F)) ▸ hp)
      (fun v hv => hcover v (by
        show v ∈ separatorCoverFamily G x y c m E F
        rw [separatorCoverFamily_symm (G:=G) (x:=x) (y:=y) (c:=c) (m:=m) (E:=E) (F:=F)]
        exact hv))
      ⟨(separatorSide_symm (G:=G) (x:=x) (y:=y) (c:=c) (m:=m) (E:=E) (F:=F)) ▸ h,eq ▸ hq⟩ hqn
  · exact P.finish_right D hG hsmall hHole hbad hA hB hC B K hp hcover ⟨h,hq⟩ hqn

/-- Manuscript statement: `thm:edge-induction`.
-/
theorem edgeConclusion_of_smaller {x y : V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hxy : G.Adj x y) (hnd : (edgeResidual G x y).Nonempty) :
    ∃ v ∈ edgeResidual G x y, Bisimplicial G v := by
  classical
  by_contra hn
  have hbad : ∀ v ∈ edgeResidual G x y, ¬ Bisimplicial G v :=
    fun v hv hgood => hn ⟨v,hv,hgood⟩
  have D := edgeCounterexampleData_of_counterexample hxy hG hsmall hnd hbad
  obtain ⟨hA,hB⟩ := D.exclusive_cliques hG hsmall hHole hbad
  have hC := D.common_clique hG hsmall hHole hA hB hbad
  obtain ⟨c,m,P⟩ := D.exists_separator_pivot hG hsmall hHole hA hB hbad
  exact P.finish D hG hsmall hHole hbad hA hB hC

end EvenHoleFreeGraphs
