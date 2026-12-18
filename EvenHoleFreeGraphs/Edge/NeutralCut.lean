module

public import EvenHoleFreeGraphs.Edge.NeutralSeparator

/-! Assemble the clique cut, then use maximality to show that
its two-sided part misses the whole common attachment family. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The retained side of the separator: the component `E` together with the one-sided boundary towards `E`. -/
def separatorSide (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Set V :=
  E ∪ separatorOneSided G x y c m E F

/-- The clique cut of the separator: the support of `c` together with the two-sided boundary. -/
def separatorCut (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Set V :=
  supportIn G (edgeResidual G x y) c ∪ separatorTwoSided G x y c m E F

/-- The support of `c` misses both components. -/
theorem SeparatorSplit.support_misses_components {x y c m : V} {E F : Set V}
    (B : SeparatorSplit G x y c m E F) (P : SeparatorPivot G x y c m)
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    Disjoint (supportIn G (edgeResidual G x y) c) (E∪F) := by
  apply Set.disjoint_left.mpr
  intro s hs h
  have ho : s ∈ separatorOutside G x y m :=
    h.elim (fun h => B.left.subset h) (fun h => B.right.subset h)
  exact P.outside_misses_common D hG hsmall hHole hbad ho hs.1.symm

/-- Clique-cut certificate for the separator with components `E` and `F`: the cut is a clique, the sides are branch-separated, each terminal lies in its side, and the two sides cover the join set outside the cut. -/
structure SeparatorCutData (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Prop where
  clique : G.IsClique (separatorCut G x y c m E F)
  separated : BranchSeparated G (separatorSide G x y c m E F) (separatorSide G x y c m F E)
  leftTerminal : edgeLeft G x y ⊆ separatorSide G x y c m E F
  rightTerminal : edgeLeft G y x ⊆ separatorSide G x y c m F E
  leftDisjoint : Disjoint (separatorCut G x y c m E F) (separatorSide G x y c m E F)
  rightDisjoint : Disjoint (separatorCut G x y c m E F) (separatorSide G x y c m F E)
  leftSubset : separatorSide G x y c m E F ⊆ edgeJoinOld G x y
  rightSubset : separatorSide G x y c m F E ⊆ edgeJoinOld G x y
  cutResidual : separatorCut G x y c m E F ⊆ edgeResidual G x y
  cover : edgeJoinOld G x y ⊆ separatorCut G x y c m E F ∪
    (separatorSide G x y c m E F ∪ separatorSide G x y c m F E)

/-- The boundary classification and the three separator
properties give a partition into the cut and two sides.

Manuscript statement: `lem:neutral-cut`.
-/
theorem SeparatorPivot.cut_data {x y c m : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hC : G.IsClique (edgeCommon G x y))
    (B : SeparatorSplit G x y c m E F) :
    SeparatorCutData G x y c m E F := by
  classical
  have hS := D.common_support_clique hG hsmall hHole hbad P.maximal.1.1
  have hT := B.two_sided_clique hG
  have hTS := P.two_sided_complete_support D hG hsmall hHole hbad B
  have hST := B.support_misses_components P D hG hsmall hHole hbad
  have hanti := P.one_sided_anticomplete D hG hsmall hHole hbad B
  have hsep : BranchSeparated G (separatorSide G x y c m E F) (separatorSide G x y c m F E) := by
    constructor
    · apply Set.disjoint_left.mpr
      intro z hz hw
      rcases hz with hz|hz <;> rcases hw with hw|hw
      · exact Set.disjoint_left.mp B.separated.1 hz hw
      · exact (B.boundary_outside hw.1).1 hz
      · exact (B.boundary_outside hz.1).2 hw
      · exact hz.2.2 hw.2.1
    · intro u hu v hv huv
      rcases hu with hu|hu <;> rcases hv with hv|hv
      · exact B.separated.2 u hu v hv huv
      · exact hv.2.2 ⟨u,hu,huv.symm⟩
      · exact hu.2.2 ⟨v,hv,huv⟩
      · exact hanti u hu v hv huv
  refine ⟨?_,hsep,fun _ h => Or.inl (B.leftTerminal h),
    fun _ h => Or.inl (B.rightTerminal h),?_,?_,?_,?_,?_,?_⟩
  · intro u hu v hv hne
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact hS hu hv hne
    · exact (hTS v hv u hu).symm
    · exact hTS u hu v hv
    · exact hT hu hv hne
  · apply Set.disjoint_left.mpr
    intro z hz hw
    rcases hz with hz|hz <;> rcases hw with hw|hw
    · exact Set.disjoint_left.mp hST hz (Or.inl hw)
    · exact hw.1.2 hz
    · exact (B.boundary_outside hz.1).1 hw
    · exact hw.2.2 hz.2.2
  · apply Set.disjoint_left.mpr
    intro z hz hw
    rcases hz with hz|hz <;> rcases hw with hw|hw
    · exact Set.disjoint_left.mp hST hz (Or.inr hw)
    · exact hw.1.2 hz
    · exact (B.boundary_outside hz.1).2 hw
    · exact hw.2.2 hz.2.1
  · intro z hz
    exact hz.elim (fun h => (B.left.subset h).1) (fun h => Or.inl h.1.1.2)
  · intro z hz
    exact hz.elim (fun h => (B.right.subset h).1) (fun h => Or.inl h.1.1.2)
  · intro z hz
    exact hz.elim (fun h => h.2) (fun h => h.1.1.2)
  · intro z hz
    by_cases hs : z ∈ supportIn G (edgeResidual G x y) c
    · exact Or.inl (Or.inl hs)
    by_cases hm : z ∈ closedNeighborhood G m
    · have hzm : z≠m := fun h => hs (h.symm ▸ P.support)
      have hzM : z ∈ edgeResidual G x y := by
        rcases hz with h|ha|hb
        · exact h
        · exact False.elim ((P.left_outside hG ha).2 hm)
        · exact False.elim ((P.right_outside hG hb).2 hm)
      have hu : z ∈ separatorBoundary G x y c m := ⟨⟨hm.resolve_left hzm,hzM⟩,hs⟩
      rcases P.boundary_contacts_side D hG hC hbad B hu with he|hf
      · by_cases hf : HasContact G z F
        · exact Or.inl (Or.inr ⟨hu,he,hf⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨hu,he,hf⟩))
      · by_cases he : HasContact G z E
        · exact Or.inl (Or.inr ⟨hu,he,hf⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hu,hf,he⟩))
    · exact Or.inr ((B.cover ⟨hz,hm⟩).elim (fun h => Or.inl (Or.inl h))
        (fun h => Or.inr (Or.inl h)))

/-- The two-sided part cannot be empty: the cut would otherwise
be S_c, and a clean connector could not join the terminal sides.

Manuscript statement: `lem:neutral-cut`.
-/
theorem SeparatorPivot.two_sided_nonempty {x y c m : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (K : SeparatorCutData G x y c m E F) :
    (separatorTwoSided G x y c m E F).Nonempty := by
  classical
  by_contra hn
  obtain ⟨q,hq,hcq⟩ := D.properSupport c (edgeCommon_attachment P.maximal.1.1)
  obtain ⟨L,hL,_⟩ := exists_support_component hq hcq
  obtain ⟨⟨a,ha,_,k,hk,hak⟩,⟨b,hb,_,l,hl,hbl⟩⟩ :=
    D.common_component_contacts hG hsmall hbad P.maximal.1.1 hL
  have hsub : L ⊆ separatorSide G x y c m E F ∪ separatorSide G x y c m F E := by
    intro z hz
    have hm := hL.subset hz
    rcases K.cover (Or.inl hm.1) with h|h
    · exact False.elim (h.elim hm.2 (fun ht => hn ⟨z,ht⟩))
    · exact h
  have hkLeft : k ∈ separatorSide G x y c m E F := by
    rcases hsub hk with h|h
    · exact h
    · exact False.elim (K.separated.2 a (K.leftTerminal ha) k h hak)
  have hlRight : l ∈ separatorSide G x y c m F E := by
    rcases hsub hl with h|h
    · exact False.elim (K.separated.2 l h b (K.rightTerminal hb) hbl.symm)
    · exact h
  have hall := hL.connected (separatorSide G x y c m E F) ⟨k,hk,hkLeft⟩ (by
    intro u hu v hv huv
    rcases hsub hv with h|h
    · exact h
    · exact False.elim (K.separated.2 u hu.2 v h huv))
  exact Set.disjoint_left.mp K.separated.1 (hall hl) hlRight

/-- A vertex outside a maximal neutral support but complete to it
cannot see a common attachment. Indeed, such a neighbour would have
a strictly larger support containing the original neutral support.

This is a consequence of maximality alone, not of the component
decomposition or the choice of the deletion witness.

Manuscript statement: `lem:maximal-support`.
-/
theorem MaximalNeutralSupport.complete_boundary_misses_common {x y c u : V}
    (P : MaximalNeutralSupport G x y c) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hC : G.IsClique (edgeCommon G x y))
    (huM : u ∈ edgeResidual G x y)
    (huS : u ∉ supportIn G (edgeResidual G x y) c)
    (hu : ∀ s ∈ supportIn G (edgeResidual G x y) c, G.Adj u s) :
    ∀ e ∈ edgeCommon G x y, ¬ G.Adj u e := by
  intro e he hue
  have hce : c≠e := fun h => huS ⟨h.symm ▸ hue.symm,huM⟩
  have hsub : supportIn G (edgeResidual G x y) c ⊆
      supportIn G (edgeResidual G x y) e := by
    intro s hs
    by_contra hn
    exact adjacent_support_differences_anticomplete (squareFree_of_evenHoleFree hG)
      (hC P.1.1 he hce)
      (attachment_outside_residual (edgeCommon_attachment P.1.1))
      (attachment_outside_residual (edgeCommon_attachment he))
      s ⟨hs,hn⟩ u ⟨⟨hue.symm,huM⟩,huS⟩ (hu s hs).symm
  obtain ⟨m,hm, hcm⟩ := D.effective c (edgeCommon_attachment P.1.1)
  have hmE := hsub ⟨hcm,hm⟩
  have hneutral : e ∈ edgeCommonNeutral G x y := by
    rcases D.common_orientation hG hsmall hHole hA hB hbad he with h|h|h
    · exact False.elim (neutral_support_misses_left hG P.1
        (show m ∈ supportIn G (edgeResidual G x y) c from ⟨hcm,hm⟩)
        (h.2.1 hmE).2)
    · exact False.elim (neutral_support_misses_right hG P.1
        (show m ∈ supportIn G (edgeResidual G x y) c from ⟨hcm,hm⟩)
        (h.2.1 hmE).2)
    · exact h.1
  exact P.2 e hneutral
    ⟨hsub,fun h => huS (h ⟨hue.symm,huM⟩)⟩

/-- The two-sided part is a complete boundary of the maximal
neutral support; maximality excludes all its common contacts.

Manuscript statement: `lem:maximal-support`.
-/
theorem SeparatorPivot.two_sided_misses_common {x y c m : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hC : G.IsClique (edgeCommon G x y))
    (B : SeparatorSplit G x y c m E F) :
    Anticomplete G (separatorTwoSided G x y c m E F) (edgeCommon G x y) := by
  intro u hu
  exact P.maximal.complete_boundary_misses_common D hG hsmall hHole hbad hA hB hC
    hu.1.1.2 hu.1.2 (P.two_sided_complete_support D hG hsmall hHole hbad B u hu)

end EvenHoleFreeGraphs
