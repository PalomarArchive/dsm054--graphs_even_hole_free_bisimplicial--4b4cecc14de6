module

public import EvenHoleFreeGraphs.Edge.CommonClique
public import EvenHoleFreeGraphs.Induction.LocalProtection
public import EvenHoleFreeGraphs.Connectors.TerminalPaths

/-! The maximal neutral support and its deletion witness.
The split is established before any parity or shortening test. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- `c` is a neutral common attachment whose residual support is maximal among neutral common attachments. -/
def MaximalNeutralSupport (G : SimpleGraph V) (x y c : V) : Prop :=
  c ∈ edgeCommonNeutral G x y ∧
    ∀ e ∈ edgeCommonNeutral G x y, ¬ (supportIn G (edgeResidual G x y) c ⊂
      supportIn G (edgeResidual G x y) e)

/-- The exclusive join set outside the closed neighbourhood of `m`. -/
def separatorOutside (G : SimpleGraph V) (x y m : V) : Set V :=
  edgeJoinOld G x y \ closedNeighborhood G m

/-- The residual support of `m` that is not already in the support of `c`. -/
def separatorBoundary (G : SimpleGraph V) (x y c m : V) : Set V :=
  supportIn G (edgeResidual G x y) m \ supportIn G (edgeResidual G x y) c

/-- A pivot: a maximal neutral common attachment `c` and a vertex `m` in its support such that `m` is bisimplicial in the graph minus `c`. -/
structure SeparatorPivot (G : SimpleGraph V) (x y c m : V) : Prop where
  maximal : MaximalNeutralSupport G x y c
  support : m ∈ supportIn G (edgeResidual G x y) c
  good : ∀ h : m ∈ ({c} : Set V)ᶜ,
    Bisimplicial (G.induce ({c} : Set V)ᶜ) ⟨m,h⟩

/-- An edge counterexample has a separator pivot. Choose an
inclusion-maximal neutral support using `neutral_nonempty`, then a
deletion witness in that support. Common cliqueness is not needed
for this selection; it is used by the subsequent separator proof.

Manuscript proof: `thm:edge-induction`.
-/
theorem EdgeCounterexampleData.exists_separator_pivot {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    ∃ c m, SeparatorPivot G x y c m := by
  classical
  obtain ⟨c₀,hc₀⟩ := D.neutral_nonempty hG hsmall hHole hA hB hbad
  obtain ⟨c,hc,hmax⟩ := exists_ncard_max_member
    (show (edgeCommonNeutral G x y).toFinset.Nonempty from ⟨c₀,Set.mem_toFinset.mpr hc₀⟩)
    (fun c => supportIn G (edgeResidual G x y) c)
  have hc' := Set.mem_toFinset.mp hc
  have hcmax : MaximalNeutralSupport G x y c := by
    refine ⟨hc',?_⟩
    intro e he hstrict
    have hlt := Set.ncard_lt_ncard hstrict (Set.toFinite _)
    have hle := hmax e (Set.mem_toFinset.mpr he)
    omega
  let U : Set V := ({c} : Set V)ᶜ
  let : Fintype U := Fintype.ofFinite U
  have hQS : ({x,y} : Set V) ⊆ U := by
    rintro z (h|h) hz
    · exact hc'.1.1 (Or.inl ((show z=c from hz).symm.trans h))
    · exact hc'.1.1 (Or.inr (hz.symm.trans h))
  obtain ⟨q,hq⟩ := D.nonempty
  have hqU : q ∈ U := fun h =>
    attachment_outside_residual (edgeCommon_attachment hc'.1) (h ▸ hq)
  obtain ⟨m,hm,hgood⟩ := exists_restricted_witness (S:=U) hG hsmall
    (Or.inr (adjacent_pair_protector D.edge)) hQS
    ⟨c,fun h => h rfl⟩ ⟨q,hqU,hq⟩
  have hcm : G.Adj c (m:V) := by
    by_contra hn
    apply hbad m hm
    apply bisimplicial_of_induce _ hgood
    intro z hz he
    exact hn ((show z=c from he) ▸ hz.symm)
  refine ⟨c,m,⟨hcmax,⟨hcm,hm⟩,?_⟩⟩
  intro h
  exact hgood

omit [Fintype V] in
/-- The left exclusive family lies outside the closed neighbourhood of `m`. -/
theorem SeparatorPivot.left_outside {x y c m : V}
    (P : SeparatorPivot G x y c m) (hG : EvenHoleFree G) :
    edgeLeft G x y ⊆ separatorOutside G x y m := by
  intro a ha
  refine ⟨Or.inr (Or.inl ha),?_⟩
  rintro (h|h)
  · exact attachment_outside_residual (edgeLeft_attachment ha) (h.symm ▸ P.support.2)
  · exact neutral_support_misses_left hG P.maximal.1 P.support ⟨a,ha,h⟩

omit [Fintype V] in
/-- The right exclusive family lies outside the closed neighbourhood of `m`. -/
theorem SeparatorPivot.right_outside {x y c m : V}
    (P : SeparatorPivot G x y c m) (hG : EvenHoleFree G) :
    edgeLeft G y x ⊆ separatorOutside G x y m := by
  intro b hb
  refine ⟨Or.inr (Or.inr hb),?_⟩
  rintro (h|h)
  · exact attachment_outside_residual (edgeRight_attachment hb) (h.symm ▸ P.support.2)
  · exact neutral_support_misses_right hG P.maximal.1 P.support ⟨b,hb,h⟩

/-- A connected region outside N[m] cannot meet both terminal
cliques, since an exclusive connector in it misses m. -/
theorem SeparatorPivot.outside_misses_side {x y c m : V} {E : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hE : CutConnected G E) (hsub : E ⊆ separatorOutside G x y m) :
    Disjoint E (edgeLeft G x y) ∨ Disjoint E (edgeLeft G y x) := by
  exact neutral_missed_region_disjoint_side hG hHole D.edge hbad
    (fun z hz => (hsub hz).1) hE P.support.2
    (neutral_support_misses_left hG P.maximal.1 P.support)
    (neutral_support_misses_right hG P.maximal.1 P.support)
    (fun hm => (hsub hm).2 (Or.inl rfl))
    (fun ⟨z,hz,hmz⟩ => (hsub hz).2 (Or.inr hmz))

/-- A third component would be a proper region protected by the
edge cm. All of its common boundary vertices see c. -/
theorem SeparatorPivot.no_third_component {x y c m : V} {E : Set V}
    (P : SeparatorPivot G x y c m)
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hC : G.IsClique (edgeCommon G x y))
    (F : RegionComponent G (separatorOutside G x y m) E)
    (hA : Disjoint E (edgeLeft G x y)) (hB : Disjoint E (edgeLeft G y x)) :
    False := by
  classical
  have hEM : E ⊆ edgeResidual G x y := by
    intro z hz
    rcases (F.subset hz).1 with hm|ha|hb
    · exact hm
    · exact False.elim (Set.disjoint_left.mp hA hz ha)
    · exact False.elim (Set.disjoint_left.mp hB hz hb)
  have hEQ : E ⊆ antineighborhood G ({c,m} : Set V) := by
    intro z hz
    have hzM := hEM hz
    have hn := (F.subset hz).2
    have hzc : z≠c := fun h =>
      attachment_outside_residual (edgeCommon_attachment P.maximal.1.1) (h ▸ hzM)
    have hzm : z≠m := fun h => hn (Or.inl h)
    have hnzm : ¬ G.Adj z m := fun h => hn (Or.inr h.symm)
    have hnzc : ¬ G.Adj z c := fun h =>
      hnzm (D.common_support_clique hG hsmall hHole hbad P.maximal.1.1
        ⟨h.symm,hzM⟩ P.support hzm)
    exact ⟨fun h => h.elim hzc hzm,by
      rintro q (h|h)
      · exact h.symm ▸ hnzc
      · exact h.symm ▸ hnzm⟩
  have hboundary : ∀ z, z ∉ E → HasContact G z E →
      z ∈ ({c,m} : Set V) ∨ HasContact G z ({c,m} : Set V) := by
    intro z hz ⟨v,hv,hzv⟩
    have hzxy : z ∉ ({x,y} : Set V) := fun h => (hEM hv).2 z h hzv.symm
    have hH : z ∈ edgeJoinOld G x y → z ∈ closedNeighborhood G m := by
      intro h
      by_contra hn
      exact hz (F.closed v hv z ⟨h,hn⟩ hzv.symm)
    rcases edge_exterior_cases hzxy with hm|ha|hb|hc
    · rcases hH (Or.inl hm) with h|h
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨m,Or.inr rfl,h.symm⟩
    · exact False.elim ((P.left_outside hG ha).2 (hH (Or.inr (Or.inl ha))))
    · exact False.elim ((P.right_outside hG hb).2 (hH (Or.inr (Or.inr hb))))
    · by_cases h : z=c
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨c,Or.inl rfl,hC hc P.maximal.1.1 h⟩
  have hxQ : x ∉ ({c,m} : Set V) := by
    rintro (h|h)
    · exact P.maximal.1.1.1 (Or.inl h.symm)
    · exact (edgeResidual_data P.support.2).1 h.symm
  have hxE : x ∉ E := fun h => (edgeResidual_data (hEM h)).1 rfl
  have hxN : ¬ HasContact G x E := by
    rintro ⟨z,hz,hxz⟩
    exact (edgeResidual_data (hEM hz)).2.2.1 hxz.symm
  obtain ⟨z,hz,hgood⟩ := exists_bisimplicial_of_local_protector hG hsmall
    (Or.inr (adjacent_pair_protector P.support.1)) F.nonempty hEQ hboundary
    ⟨x,hxQ,hxE,hxN⟩
  exact hbad z (hEM hz) hgood

/-- The outside separator splits into two branch-separated region components `E` and `F`, containing the left and right exclusive families respectively. -/
structure SeparatorSplit (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Prop where
  left : RegionComponent G (separatorOutside G x y m) E
  right : RegionComponent G (separatorOutside G x y m) F
  leftTerminal : edgeLeft G x y ⊆ E
  rightTerminal : edgeLeft G y x ⊆ F
  separated : BranchSeparated G E F
  cover : separatorOutside G x y m ⊆ E∪F

/-- Manuscript statement: `lem:two-components`.
-/
theorem SeparatorPivot.exists_split {x y c m : V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hC : G.IsClique (edgeCommon G x y))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    ∃ E F, SeparatorSplit G x y c m E F := by
  classical
  obtain ⟨E,hE,hAE⟩ := exists_region_component_containing D.leftNonempty
    (clique_cutConnected hA) (P.left_outside hG)
  obtain ⟨F,hF,hBF⟩ := exists_region_component_containing D.rightNonempty
    (clique_cutConnected hB) (P.right_outside hG)
  obtain ⟨a,ha⟩ := D.leftNonempty
  obtain ⟨b,hb⟩ := D.rightNonempty
  have hEB : Disjoint E (edgeLeft G y x) := by
    rcases P.outside_misses_side D hG hHole hbad hE.connected hE.subset with h|h
    · exact False.elim (Set.disjoint_left.mp h (hAE ha) ha)
    · exact h
  have hEF := hE.disjoint_of_not_mem hF (hBF hb)
    (fun h => Set.disjoint_left.mp hEB h hb)
  refine ⟨E,F,⟨hE,hF,hAE,hBF,⟨hEF,hE.anticomplete_of_disjoint hF hEF⟩,?_⟩⟩
  intro z hz
  by_contra hn
  obtain ⟨L,hL,hzL⟩ := exists_region_component hz
  have hEL := hE.disjoint_of_not_mem hL hzL (fun h => hn (Or.inl h))
  have hFL := hF.disjoint_of_not_mem hL hzL (fun h => hn (Or.inr h))
  exact P.no_third_component D hG hsmall hHole hbad hC hL
    (Set.disjoint_left.mpr (fun a ha' ha => Set.disjoint_left.mp hEL (hAE ha) ha'))
    (Set.disjoint_left.mpr (fun b hb' hb => Set.disjoint_left.mp hFL (hBF hb) hb'))

end EvenHoleFreeGraphs
