module

public import EvenHoleFreeGraphs.Edge.NeutralSplit

/-! The boundary of the deletion neighbourhood. A dominated restriction excludes
vertices with no component contact. The terminal paths have odd length and lie
in the component they end in. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A boundary vertex is a residual vertex adjacent to `m` and not to `c`. -/
theorem separatorBoundary_data {x y c m u : V}
    (hu : u ∈ separatorBoundary G x y c m) :
    u ∈ edgeResidual G x y ∧ G.Adj m u ∧ ¬ G.Adj c u :=
  ⟨hu.1.2,hu.1.1,fun h => hu.2 ⟨h,hu.1.2⟩⟩

omit [Fintype V] in
/-- A common attachment adjacent to a boundary vertex is adjacent to the pivot `m`. -/
theorem SeparatorPivot.common_neighbor_sees_pivot {x y c m u e : V}
    (P : SeparatorPivot G x y c m)
    (hG : EvenHoleFree G) (hC : G.IsClique (edgeCommon G x y))
    (hu : u ∈ separatorBoundary G x y c m)
    (he : e ∈ edgeCommon G x y) (heu : G.Adj e u) :
    G.Adj e m := by
  classical
  have huc := (separatorBoundary_data hu).2.2
  have hne : e≠c := fun h => huc (h ▸ heu)
  have hcE : G.Adj c e := hC P.maximal.1.1 he hne.symm
  by_contra hem
  have hm := P.support
  exact adjacent_support_differences_anticomplete (squareFree_of_evenHoleFree hG)
    hcE
    (attachment_outside_residual (edgeCommon_attachment P.maximal.1.1))
    (attachment_outside_residual (edgeCommon_attachment he))
    m ⟨hm,fun h => hem h.1⟩
    u ⟨⟨heu,hu.1.2⟩,hu.2⟩ hu.1.1

/-- A boundary vertex missing both components would have its
entire neighbourhood dominated by the deletion witness.

Manuscript proof: `lem:neutral-cut`.
-/
theorem SeparatorPivot.boundary_contacts_side {x y c m u : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (_D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hC : G.IsClique (edgeCommon G x y))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (B : SeparatorSplit G x y c m E F)
    (hu : u ∈ separatorBoundary G x y c m) :
    HasContact G u E ∨ HasContact G u F := by
  classical
  by_contra hn
  obtain ⟨huM,hmu,hcu⟩ := separatorBoundary_data hu
  have hH (z : V) (hz : z ∈ edgeJoinOld G x y) (huz : G.Adj u z) :
      z ∈ closedNeighborhood G m := by
    by_contra h
    rcases B.cover ⟨hz,h⟩ with h|h
    · exact hn (Or.inl ⟨z,h,huz⟩)
    · exact hn (Or.inr ⟨z,h,huz⟩)
  have hsub : closedNeighborhood G u ⊆ closedNeighborhood G m := by
    intro z hz
    rcases hz with he|had
    · exact Or.inr (he.symm ▸ hmu)
    have hzQ : z ∉ ({x,y} : Set V) := fun h => huM.2 z h had
    rcases edge_exterior_cases hzQ with hm|ha|hb|he
    · exact hH z (Or.inl hm) had
    · exact hH z (Or.inr (Or.inl ha)) had
    · exact hH z (Or.inr (Or.inr hb)) had
    · exact Or.inr (P.common_neighbor_sees_pivot hG hC hu he had.symm).symm
  let U : Set V := ({c} : Set V)ᶜ
  let : Fintype U := Fintype.ofFinite U
  have hmU : m ∈ U := fun h =>
    attachment_outside_residual (edgeCommon_attachment P.maximal.1.1) (h ▸ P.support.2)
  apply hbad u huM
  exact bisimplicial_of_dominated_restriction (m:=⟨m,hmU⟩)
    hmu.ne.symm hsub (by
      intro z hz h
      exact hcu (h ▸ hz.1.symm)) (P.good hmU)

omit [Fintype V] in
/-- The left component misses the right exclusive family. -/
theorem SeparatorSplit.left_misses_right_terminal {x y c m : V} {E F : Set V}
    (B : SeparatorSplit G x y c m E F) :
    Disjoint E (edgeLeft G y x) :=
  Set.disjoint_left.mpr (fun _ he hb => Set.disjoint_left.mp B.separated.1 he (B.rightTerminal hb))
/-- A component vertex misses c, since S_c is a clique containing
the pivot m. This applies to both the residual and terminal part. -/
theorem SeparatorPivot.outside_misses_common {x y c m z : V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hz : z ∈ separatorOutside G x y m) : ¬ G.Adj z c := by
  intro h
  rcases hz.1 with hm|ha|hb
  · have hzm : z≠m := fun h => hz.2 (Or.inl h)
    exact hz.2 (Or.inr (D.common_support_clique hG hsmall hHole hbad
      P.maximal.1.1 P.support ⟨h.symm,hm⟩ hzm.symm))
  · exact P.maximal.1.2.1 ⟨z,ha,h.symm⟩
  · exact P.maximal.1.2.2 ⟨z,hb,h.symm⟩

/-- A terminal path starts at a boundary vertex u, ends in A,
and otherwise lies in the residual part of the left component.
The closure u-m-c-x-a has four edges.

Manuscript statement: `lem:neutral-cut`.
-/
theorem SeparatorPivot.left_terminal_path {x y c m u : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (B : SeparatorSplit G x y c m E F)
    (hu : u ∈ separatorBoundary G x y c m) (huE : HasContact G u E) :
    ∃ a ∈ edgeLeft G x y, ∃ Q : InducedPath G u a,
      Q.length%2=1 ∧ Q.interior ⊆ E∩edgeResidual G x y ∧
      Q.support ⊆ insert u E := by
  have huM := hu.1.2
  have hmu := hu.1.1
  have huout : u ∉ E := fun h => (B.left.subset h).2 (Or.inr hmu)
  have huA : u ∉ edgeLeft G x y := fun h =>
    attachment_outside_residual (edgeLeft_attachment h) huM
  obtain ⟨a,ha,Q,hp,hQI,hQS⟩ := exists_first_target_path B.left.connected huout huA
    huE (by
      obtain ⟨a,ha⟩ := D.leftNonempty
      exact ⟨a,B.leftTerminal ha,ha⟩)
  have hI : Q.interior ⊆ E∩edgeResidual G x y := by
    intro z hz
    have h := hQI hz
    have hzM : z ∈ edgeResidual G x y := by
      rcases (B.left.subset h.1).1 with hm|ha|hb
      · exact hm
      · exact False.elim (h.2 ha)
      · exact False.elim (Set.disjoint_left.mp B.left_misses_right_terminal h.1 hb)
    exact ⟨h.1,hzM⟩
  have hmout : m ∉ Q.support := by
    intro h
    rcases hQS h with he|he
    · exact hmu.ne he
    · exact (B.left.subset he).2 (Or.inl rfl)
  have hcout : c ∉ Q.support := by
    intro h
    rcases hQS h with he|he
    · exact attachment_outside_residual (edgeCommon_attachment P.maximal.1.1) (he.symm ▸ huM)
    · exact (edgeJoinOld_avoids (B.left.subset he).1).2 P.maximal.1.1
  have hxout : x ∉ Q.support := by
    intro h
    rcases hQS h with he|he
    · exact (edgeResidual_data huM).1 he.symm
    · exact (edgeJoinOld_avoids (B.left.subset he).1).1 (Or.inl rfl)
  have hpar := path_even_closure_odd hG Q hp P.support.1.symm P.maximal.1.1.2.1
    (edgeResidual_data P.support.2).1 (edgeResidual_data P.support.2).2.2.1
    hmout hcout hxout
    (by
      intro z hz
      constructor
      · intro h
        rcases hQS hz with he|he
        · exact he
        · exact False.elim ((B.left.subset he).2 (Or.inr h.symm))
      · intro he
        exact he.symm ▸ hmu.symm)
    (by
      intro z hz
      constructor
      · intro h
        rcases Q.support_endpoint_or_interior hz with he|he|he
        · exact False.elim ((edgeResidual_data huM).2.2.1 (he ▸ h))
        · exact he
        · exact False.elim ((edgeResidual_data (hI he).2).2.2.1 h)
      · intro he
        exact he.symm ▸ ha.2.2.1)
    (by
      intro z hz h
      rcases hQS hz with he|he
      · exact (separatorBoundary_data hu).2.2 (he ▸ h.symm)
      · exact P.outside_misses_common D hG hsmall hHole hbad (B.left.subset he) h)
  exact ⟨a,ha.2,Q,hpar,hI,hQS⟩

omit [Fintype V] in
/-- Exchange the protectors and their corresponding components in the
pivot data. This symmetry gives the right terminal path from the left
terminal path without a second parity proof. -/
theorem SeparatorPivot.symm_protector {x y c m : V}
    (P : SeparatorPivot G x y c m) : SeparatorPivot G y x c m := by
  have eq := edgeResidual_symm (G:=G) x y
  refine ⟨⟨neutral_common_symm P.maximal.1,?_⟩,⟨P.support.1,eq ▸ P.support.2⟩,P.good⟩
  intro e he h
  rw [← eq] at h
  exact P.maximal.2 e (neutral_common_symm he) h

omit [Fintype V] in
/-- The outside separator is symmetric in `x` and `y`. -/
theorem separatorOutside_symm (x y m : V) :
    separatorOutside G x y m=separatorOutside G y x m := by
  unfold separatorOutside edgeJoinOld
  rw [edgeResidual_symm (G:=G) x y,Set.union_comm (edgeLeft G x y) (edgeLeft G y x)]

omit [Fintype V] in
/-- The separator boundary is symmetric in `x` and `y`. -/
theorem separatorBoundary_symm (x y c m : V) :
    separatorBoundary G x y c m=separatorBoundary G y x c m := by
  unfold separatorBoundary
  rw [edgeResidual_symm (G:=G) x y]

omit [Fintype V] in
/-- The split with the roles of `x` and `y` exchanged, and the components swapped. -/
theorem SeparatorSplit.symm_protector {x y c m : V} {E F : Set V}
    (B : SeparatorSplit G x y c m E F) : SeparatorSplit G y x c m F E := by
  have he := separatorOutside_symm (G:=G) x y m
  refine ⟨he ▸ B.right,he ▸ B.left,B.rightTerminal,B.leftTerminal,B.separated.symm,?_⟩
  intro z hz
  exact (B.cover (he.symm ▸ hz)).elim Or.inr Or.inl

end EvenHoleFreeGraphs
