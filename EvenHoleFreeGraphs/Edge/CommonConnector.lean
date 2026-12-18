module

public import EvenHoleFreeGraphs.Edge.NeutralPair
public import EvenHoleFreeGraphs.Connectors.ContactParity

/-! The common-nonedge argument: close a connector through either protector
`x` or `y`, compare the rim contacts, and localize to show domination.
The argument uses support absorption but not the common-nonedge bridge. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Three specified distinct elements force cardinality at least three. -/
theorem three_le_ncard_of_members_finite {S : Set V} {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfin : S.Finite) : 3 ≤ S.ncard := by
  classical
  have hsub : ({a,b,c} : Set V) ⊆ S := by
    rintro z (rfl|rfl|rfl)
    · exact ha
    · exact hb
    · exact hc
  have hn := Set.ncard_le_ncard hsub hfin
  have haout : a ∉ ({b,c} : Set V) := by simp [hab,hac]
  have hbout : b ∉ ({c} : Set V) := by simp [hbc]
  rw [Set.ncard_insert_of_notMem haout,
    Set.ncard_insert_of_notMem hbout,Set.ncard_singleton] at hn
  omega

/-- A connector between two nonadjacent common attachments. -/
structure CommonConnector {c e : V} (G : SimpleGraph V)
    (P : InducedPath G c e) (x y : V) : Prop where
  commonC : c ∈ edgeCommon G x y
  commonE : e ∈ edgeCommon G x y
  distinct : c ≠ e
  nonedge : ¬ G.Adj c e
  interior : P.interior ⊆ edgeResidual G x y

omit [Fintype V] in
/-- The same connector, read with the roles of `x` and `y` exchanged. -/
theorem CommonConnector.symm_protector {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y) :
    CommonConnector G P y x :=
  ⟨edgeCommon_symm (G:=G) x y ▸ C.commonC,
    edgeCommon_symm (G:=G) x y ▸ C.commonE,
    C.distinct,C.nonedge,fun _ h => edgeResidual_symm (G:=G) x y ▸ C.interior h⟩

omit [Fintype V] in
/-- The reversed connector is a common connector between the same attachments. -/
theorem CommonConnector.reverse {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y) :
    CommonConnector G P.reverse x y :=
  ⟨C.commonE,C.commonC,C.distinct.symm,fun h => C.nonedge h.symm,
    by rw [P.reverse_interior]; exact C.interior⟩

omit [Fintype V] in
/-- A vertex of the protector pair `{x,y}` is not on the connector. -/
theorem CommonConnector.protector_outside {x y c e q : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (hq : q ∈ ({x,y} : Set V)) : q ∉ P.support := by
  intro h
  rcases P.support_endpoint_or_interior h with he|he|he
  · exact C.commonC.1 (he ▸ hq)
  · exact C.commonE.1 (he ▸ hq)
  · exact (C.interior he).1 hq

omit [Fintype V] in
/-- The support of the connector together with `x` is an induced hole. -/
theorem CommonConnector.hole {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y) :
    IsHole G (P.support ∪ ({x} : Set V)) := by
  obtain ⟨Q,hQL,hQI⟩ := exists_two_edge_path C.commonC.2.1 C.commonE.2.1.symm
    C.distinct C.nonedge
  have hd : Disjoint P.interior Q.interior := by
    rw [hQI]
    exact Set.disjoint_left.mpr (fun z hz ht => (C.interior hz).1 (Or.inl ht))
  have ha : Anticomplete G P.interior Q.interior := by
    rw [hQI]
    rintro z hz t rfl h
    exact (edgeResidual_data (C.interior hz)).2.2.1 h
  have hh := two_paths_hole_exact P Q (P.two_le_length C.distinct C.nonedge)
    (by omega) hd ha
  rw [hQI] at hh
  exact ⟨_,hh⟩

omit [Fintype V] in
/-- A common connector has odd length. -/
theorem CommonConnector.odd {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (hG : EvenHoleFree G) : P.length % 2 = 1 :=
  inducedPath_sector_odd hG P (by have := P.two_le_length C.distinct C.nonedge; omega)
    C.commonC.2.1 C.commonE.2.1.symm
    (fun h => (C.interior h).1 (Or.inl rfl))
    (fun z hz h => (edgeResidual_data (C.interior hz)).2.2.1 h.symm)

omit [Fintype V] in
/-- A common connector has length at least three. -/
theorem CommonConnector.three_le_length {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (hG : EvenHoleFree G) : 3 ≤ P.length := by
  have := P.two_le_length C.distinct C.nonedge
  have := C.odd hG
  omega

omit [Fintype V] in
/-- The first interior vertex of a common connector lies in the support of `c`. -/
theorem CommonConnector.first_support {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (hG : EvenHoleFree G) :
    P.vertexAt 1 ∈ supportIn G (edgeResidual G x y) c := by
  have hp := C.three_le_length hG
  refine ⟨?_,C.interior (P.vertexAt_interior (by omega) (by omega))⟩
  have h := (P.vertexAt_adj_iff (i:=0) (j:=1) (Nat.zero_le _) (by omega)).2 (Or.inl rfl)
  rwa [P.vertexAt_zero] at h

/-- The two holes differ in exactly one neighbour of an exclusive
attachment. Therefore it has at most two neighbours on the path.

Manuscript proof: `lem:common-clique`.
-/
theorem CommonConnector.left_contact_card_le_two {x y c e a : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (hG : EvenHoleFree G) (ha : a ∈ edgeLeft G x y) :
    (supportIn G P.support a).ncard ≤ 2 := by
  classical
  have haP : a ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact ha.2.2 (he.symm ▸ C.commonC.2.2)
    · exact ha.2.2 (he.symm ▸ C.commonE.2.2)
    · exact attachment_outside_residual (edgeLeft_attachment ha) (C.interior he)
  let S := supportIn G P.support a
  have hxS : x ∉ S := fun h => C.protector_outside (Or.inl rfl) h.2
  have hX : supportIn G (P.support ∪ ({x} : Set V)) a = insert x S := by
    ext z
    change (G.Adj a z ∧ (z ∈ P.support ∨ z=x)) ↔ z=x ∨ (G.Adj a z ∧ z ∈ P.support)
    constructor
    · rintro ⟨h,h'|h'⟩
      · exact Or.inr ⟨h,h'⟩
      · exact Or.inl h'
    · rintro (rfl|h)
      · exact ⟨ha.2.1,Or.inr rfl⟩
      · exact ⟨h.1,Or.inl h.2⟩
  have hY : supportIn G (P.support ∪ ({y} : Set V)) a = S := by
    ext z
    change (G.Adj a z ∧ (z ∈ P.support ∨ z=y)) ↔ G.Adj a z ∧ z ∈ P.support
    constructor
    · rintro ⟨h,h'|h'⟩
      · exact ⟨h,h'⟩
      · exact False.elim (ha.2.2 (h' ▸ h))
    · exact fun h => ⟨h.1,Or.inl h.2⟩
  have haX : a ∉ P.support ∪ ({x} : Set V) := fun h => h.elim haP (fun h => ha.1 (Or.inl h))
  have haY : a ∉ P.support ∪ ({y} : Set V) := fun h => h.elim haP (fun h => ha.1 (Or.inr h))
  by_contra hn
  have hy3 : 3 ≤ (supportIn G (P.support ∪ ({y} : Set V)) a).ncard := by
    rw [hY]; change 3 ≤ (supportIn G P.support a).ncard; omega
  have hxcard : (supportIn G (P.support ∪ ({x} : Set V)) a).ncard = S.ncard+1 := by
    rw [hX,Set.ncard_insert_of_notMem hxS]
  have hx3 : 3 ≤ (supportIn G (P.support ∪ ({x} : Set V)) a).ncard := by
    rw [hxcard]
    rw [hY] at hy3
    omega
  have hxo := contact_card_odd hG C.hole haX hx3
  have hyo := contact_card_odd hG C.symm_protector.hole haY hy3
  rw [hxcard] at hxo
  rw [hY] at hyo
  omega

/-- Orientation contradicts the contact-count bound: the attachment
sees the endpoint and the first two residual vertices. -/
theorem CommonConnector.left_end_neutral {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    ¬ HasContact G c (edgeLeft G x y) := by
  rintro ⟨a,ha,hca⟩
  have hp := C.three_le_length hG
  have hs := C.first_support hG
  have htM := C.interior (P.vertexAt_interior (i:=2) (by omega) (by omega))
  have hst := (P.vertexAt_adj_iff (i:=1) (j:=2) (by omega) (by omega)).2 (Or.inl rfl)
  have habs := D.oriented_support_absorption hG hsmall hHole hA hB hbad
    C.commonC ha hca.symm hs
  have has := (habs ⟨Or.inl rfl,hs.2⟩).1
  have hat := (habs ⟨Or.inr hst,htM⟩).1
  have hcP : c ∈ P.support := P.mem_support_iff_index.mpr ⟨0,Nat.zero_le _,P.vertexAt_zero⟩
  have hn := three_le_ncard_of_members_finite
    (show c ∈ supportIn G P.support a from ⟨hca.symm,hcP⟩)
    (show P.vertexAt 1 ∈ supportIn G P.support a from ⟨has,P.vertexAt_mem_support 1⟩)
    (show P.vertexAt 2 ∈ supportIn G P.support a from ⟨hat,P.vertexAt_mem_support 2⟩)
    (P.vertexAt_ne_start (by omega) (by omega)).symm
    (P.vertexAt_ne_start (by omega) (by omega)).symm hst.ne (Set.toFinite _)
  have := C.left_contact_card_le_two hG ha
  omega

/-- Manuscript proof: `lem:common-clique`. -/
theorem CommonConnector.start_neutral {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    c ∈ edgeCommonNeutral G x y :=
  ⟨C.commonC,C.left_end_neutral D hG hsmall hHole hA hB hbad,
    C.symm_protector.left_end_neutral D.symm_data hG hsmall hHole hB hA
      (fun m hm => hbad m (edgeResidual_symm (G:=G) y x ▸ hm))⟩

omit [Fintype V] in
/-- Existence of the common connector uses only connectedness and
effectiveness of the residual. -/
theorem EdgeCounterexampleData.exists_common_connector {x y c e : V}
    (D : EdgeCounterexampleData G x y)
    (hc : c ∈ edgeCommon G x y) (he : e ∈ edgeCommon G x y)
    (hne : c ≠ e) (hno : ¬ G.Adj c e) :
    ∃ P : InducedPath G c e, CommonConnector G P x y := by
  obtain ⟨P,hP⟩ := exists_inducedPath_through D.connected
    (D.effective c (edgeCommon_attachment hc))
    (D.effective e (edgeCommon_attachment he))
  exact ⟨P,⟨hc,he,hne,hno,hP⟩⟩

/-- Manuscript proof: `lem:common-clique`. -/
theorem EdgeCounterexampleData.common_nonedge_neutral_direct {x y c e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommon G x y) (he : e ∈ edgeCommon G x y)
    (hne : c ≠ e) (hno : ¬ G.Adj c e) :
    c ∈ edgeCommonNeutral G x y ∧ e ∈ edgeCommonNeutral G x y := by
  obtain ⟨P,C⟩ := D.exists_common_connector hc he hne hno
  exact ⟨C.start_neutral D hG hsmall hHole hA hB hbad,
    C.reverse.start_neutral D hG hsmall hHole hA hB hbad⟩

/-- Localize at the hole through x when the missed component has
no right attachment on its boundary. -/
theorem CommonConnector.no_missed_left_region {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (hxy : G.Adj x y) (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    {T : Set V} (F : RegionComponent G
      (edgeResidual G x y ∩ antineighborhood G P.support) T)
    (hB : Anticomplete G (edgeLeft G y x) T) : False := by
  let Q := P.support ∪ ({x} : Set V)
  have hTM : T ⊆ edgeResidual G x y := fun _ h => (F.subset h).1
  have hTQ : T ⊆ antineighborhood G Q := by
    intro v hv
    have hm := hTM hv
    have hr := (F.subset hv).2
    refine ⟨?_,?_⟩
    · rintro (h|h)
      · exact hr.1 h
      · exact (edgeResidual_data hm).1 h
    · rintro z (h|h)
      · exact hr.2 z h
      · exact h.symm ▸ (edgeResidual_data hm).2.2.1
  have hboundary : ∀ z, z ∉ T → HasContact G z T →
      z ∈ Q ∨ HasContact G z Q := by
    intro z hz ⟨v,hv,hzv⟩
    have hzxy : z ∉ ({x,y} : Set V) := fun h => (hTM hv).2 z h hzv.symm
    rcases edge_exterior_cases hzxy with hm|ha|hb|hc
    · by_cases hp : z ∈ P.support
      · exact Or.inl (Or.inl hp)
      · by_cases hcont : HasContact G z P.support
        · obtain ⟨w,hw,hzw⟩ := hcont
          exact Or.inr ⟨w,Or.inl hw,hzw⟩
        · exact False.elim (hz (F.closed v hv z
            ⟨hm,hp,fun w hw h => hcont ⟨w,hw,h⟩⟩ hzv.symm))
    · exact Or.inr ⟨x,Or.inr rfl,ha.2.1⟩
    · exact False.elim (hB z hb v hv hzv)
    · exact Or.inr ⟨x,Or.inr rfl,hc.2.1⟩
  have hyQ : y ∉ Q := by
    rintro (h|h)
    · exact C.protector_outside (Or.inr rfl) h
    · exact hxy.ne.symm h
  have hyT : y ∉ T := fun h => (edgeResidual_data (hTM h)).2.1 rfl
  have hyN : ¬ HasContact G y T := by
    rintro ⟨v,hv,h⟩
    exact (edgeResidual_data (hTM hv)).2.2.2 h.symm
  obtain ⟨v,hv,hgood⟩ := exists_bisimplicial_of_local_hole hG hsmall
    C.hole F.nonempty hTQ hboundary ⟨y,hyQ,hyT,hyN⟩
  exact hbad v (hTM hv) hgood

/-- Every common connector between nonadjacent attachments dominates
the residual: a missed component cannot contact both exclusive sides.

Manuscript proof: `lem:common-clique`.
-/
theorem CommonConnector.dominates_residual {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    ∀ m ∈ edgeResidual G x y, m ∈ P.support ∨ HasContact G m P.support := by
  classical
  intro m hm
  by_contra hn
  have hmR : m ∈ edgeResidual G x y ∩ antineighborhood G P.support :=
    ⟨hm,fun h => hn (Or.inl h),fun z hz h => hn (Or.inr ⟨z,hz,h⟩)⟩
  obtain ⟨T,F,_⟩ := exists_region_component (G:=G) hmR
  have hc := C.start_neutral D hG hsmall hHole hA hB hbad
  have hs := C.first_support hG
  have hsP := P.vertexAt_mem_support 1
  rcases neutral_missed_region_misses_side hG hHole D.edge hbad
      (fun _ h => (F.subset h).1) F.connected hs.2
      (neutral_support_misses_left hG hc hs) (neutral_support_misses_right hG hc hs)
      (fun h => (F.subset h).2.1 hsP)
      (fun ⟨z,hz,h⟩ => (F.subset hz).2.2 _ hsP h.symm) with h|h
  · have F' : RegionComponent G
        (edgeResidual G y x ∩ antineighborhood G P.support) T := by
      rw [edgeResidual_symm (G:=G) y x]
      exact F
    exact C.symm_protector.no_missed_left_region D.edge.symm hG hsmall
      (fun v hv => hbad v (edgeResidual_symm (G:=G) y x ▸ hv)) F' h
  · exact C.no_missed_left_region D.edge hG hsmall hbad F h

omit [Fintype V] in
/-- A shortest common connector exists between `c` and `e`, among residual-interior connectors. -/
theorem EdgeCounterexampleData.exists_shortest_common_connector {x y c e : V}
    (D : EdgeCounterexampleData G x y)
    (hc : c ∈ edgeCommon G x y) (he : e ∈ edgeCommon G x y)
    (hne : c ≠ e) (hno : ¬ G.Adj c e) :
    ∃ P : InducedPath G c e, CommonConnector G P x y ∧
      ∀ Q : InducedPath G c e, Q.interior ⊆ edgeResidual G x y → P.length ≤ Q.length := by
  classical
  obtain ⟨P,C⟩ := D.exists_common_connector hc he hne hno
  let F (n : ℕ) := ∃ Q : InducedPath G c e, CommonConnector G Q x y ∧ Q.length=n
  have hex : ∃ n, F n := ⟨P.length,P,C,rfl⟩
  obtain ⟨R,CR,hR⟩ := Nat.find_spec hex
  refine ⟨R,CR,?_⟩
  intro Q hQ
  rw [hR]
  exact Nat.find_min' hex (show F Q.length from ⟨Q,⟨hc,he,hne,hno,hQ⟩,rfl⟩)

end EvenHoleFreeGraphs
