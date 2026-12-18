module

public import EvenHoleFreeGraphs.Edge.NoncliqueSide

/-! Uniform incidence between exclusive and common attachments.
The proof uses a clean connector, its exclusive prefix, and the odd
first contact of a common-support vertex. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The common family is symmetric in `x` and `y`. -/
theorem edgeCommon_symm (x y : V) :
    edgeCommon G x y = edgeCommon G y x := by
  ext c
  simp only [edgeCommon,Set.mem_ofPred_eq,Set.pair_comm y x]
  tauto

omit [Fintype V] in
/-- Nonadjacent attachments with a common protector have disjoint
residual supports. This is the same shared-protector square rule
used throughout the edge branch.

Manuscript statement: `lem:uniform-incidence`.
-/
theorem exclusive_common_disjoint {x y d c : V}
    (hG : SquareFree G) (hd : d ∈ edgeLeft G x y)
    (hc : c ∈ edgeCommon G x y) (hno : ¬ G.Adj d c) :
    Disjoint (supportIn G (edgeResidual G x y) d)
      (supportIn G (edgeResidual G x y) c) := by
  apply Set.disjoint_left.mpr
  intro m hm hn
  exact hno (shared_protector_adj hG hm.2 (Or.inl rfl : x ∈ ({x,y} : Set V))
    (fun he => hd.2.2 (he.symm ▸ hc.2.2)) hd.2.1 hc.2.1 hm.1 hn.1)

/-- In a clique exclusive side, an attachment seeing the common
attachment must contact every clean connector's interior.

Manuscript statement: `lem:clean-left-contact`.
-/
theorem CleanExclusiveConnector.adjacent_left_contacts {x y c a b d : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : G.IsClique (edgeLeft G x y))
    (hd : d ∈ edgeLeft G x y) (hdc : G.Adj d c) :
    HasContact G d P.interior := by
  classical
  by_contra hn
  have hPM : P.interior ⊆ edgeResidual G x y := fun _ h => (E.interior h).1
  have hda : d≠a := fun he => E.leftMiss (he ▸ hdc).symm
  have hdb : d≠b := fun he => E.right.2.2 (he ▸ hd.2.1)
  have hdna := edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG)
    D.edge d hd b E.right
  have hdout : d ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact hda he
    · exact hdb he
    · exact attachment_outside_residual (edgeLeft_attachment hd) (hPM he)
  have hcout : c ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact E.left.2.2 (he ▸ E.common.2.2)
    · exact E.right.2.2 (he ▸ E.common.2.1)
    · exact attachment_outside_residual (edgeCommon_attachment E.common) (hPM he)
  have hyout : y ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact E.left.1 (Or.inr he.symm)
    · exact E.right.1 (Or.inl he.symm)
    · exact (edgeResidual_data (hPM he)).2.1 rfl
  have hp := P.two_le_length
    (fun he => E.right.2.2 (he ▸ E.left.2.1))
    (edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG)
      D.edge a E.left b E.right)
  have hEven := (exclusive_connector_rule hG hHole D.edge hbad E.right a E.left P hPM).1
  have hOdd := path_even_closure_odd hG P (by omega) hdc E.common.2.2
    (fun he => hd.1 (Or.inr he)) hd.2.2 hdout hcout hyout
    (by
      intro z hz
      constructor
      · intro h
        rcases P.support_endpoint_or_interior hz with he|he|he
        · exact he
        · exact False.elim (hdna (he ▸ h).symm)
        · exact False.elim (hn ⟨z,he,h.symm⟩)
      · intro he
        exact he.symm ▸ hA E.left hd hda.symm)
    (by
      intro z hz
      constructor
      · intro h
        rcases P.support_endpoint_or_interior hz with he|he|he
        · exact False.elim (E.left.2.2 (he ▸ h))
        · exact he
        · exact False.elim ((edgeResidual_data (hPM he)).2.2.2 h)
      · intro he
        exact he.symm ▸ E.right.2.1)
    (by
      intro z hz h
      rcases P.support_endpoint_or_interior hz with he|he|he
      · exact E.leftMiss (he ▸ h).symm
      · exact E.rightMiss (he ▸ h).symm
      · exact (E.interior he).2 ⟨h.symm,hPM he⟩)
  omega

omit [Fintype V] in
/-- A common-support vertex missing d has no contact with the
residual prefix seen by d, by square exclusion. -/
theorem CleanExclusiveConnector.missed_support_misses_prefix {x y c a b d s : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (hG : EvenHoleFree G) (hd : d ∈ edgeLeft G x y)
    (hdc : G.Adj d c) (hs : s ∈ supportIn G (edgeResidual G x y) c)
    (hsd : ¬ G.Adj d s) {k : ℕ} (hk : 0 < k) (hkL : k < P.length)
    (hdk : G.Adj d (P.vertexAt k)) :
    ¬ G.Adj s (P.vertexAt k) := by
  intro h
  have hp := E.interior (P.vertexAt_interior hk hkL)
  exact squareFree_of_evenHoleFree hG d (P.vertexAt k) s c
    (fun he => attachment_outside_residual (edgeLeft_attachment hd) (he.symm ▸ hs.2))
    (fun he => attachment_outside_residual (edgeCommon_attachment E.common) (he ▸ hp.1))
    hdk h.symm hs.1.symm hdc.symm hsd
    (fun h' => hp.2 ⟨h'.symm,hp.1⟩)

/-- Uniform incidence in the adjacent case, proved for an arbitrary
clean connector. The strict inclusion has an explicit witness
on the connector outside the common support. -/
theorem CleanExclusiveConnector.adjacent_left_support_strict {x y c a b d : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : G.IsClique (edgeLeft G x y))
    (hd : d ∈ edgeLeft G x y) (hdc : G.Adj d c) :
    supportIn G (edgeResidual G x y) c ⊂ supportIn G (edgeResidual G x y) d := by
  classical
  have hPM : P.interior ⊆ edgeResidual G x y := fun _ h => (E.interior h).1
  obtain ⟨w,hw,hdw⟩ := E.adjacent_left_contacts D hG hHole hbad hA hd hdc
  obtain ⟨j,hjL,hjpar,hprefix⟩ := connector_contacts_prefix (squareFree_of_evenHoleFree hG)
    (exclusive_connector_rule hG hHole D.edge hbad E.right) E.left hd
    (fun he => E.right.2.2 (he ▸ E.left.2.1))
    (attachment_outside_residual (edgeLeft_attachment hd))
    (fun he => E.right.2.2 (he ▸ hd.2.1))
    (edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) D.edge d hd b E.right)
    P hPM
  obtain ⟨k,hk,hkL,he⟩ := P.exists_interior_offset hw
  have hkj := (hprefix k hk hkL).1 (he.symm ▸ hdw)
  have hj : 0 < j := by omega
  have hjo : j%2=1 := hjpar.resolve_left (by omega)
  have hdj := (hprefix j hj hjL).2 le_rfl
  have hsub : supportIn G (edgeResidual G x y) c ⊆ supportIn G (edgeResidual G x y) d := by
    intro s hs
    refine ⟨?_,hs.2⟩
    by_contra hsd
    obtain ⟨i,l,hi,hil,hlL,hio,hlo,hsi,hsl,hbounds⟩ :=
      E.contact_extremes hG hHole D.edge hbad hs
    have hji : j < i := by
      by_contra hn
      exact E.missed_support_misses_prefix hG hd hdc hs hsd hi (by omega)
        ((hprefix i hi (by omega)).2 (by omega)) hsi
    obtain ⟨Q,hQL,hQS⟩ := P.exists_interval_path hji.le (by omega : i ≤ P.length)
    have hQM : Q.support ⊆ edgeResidual G x y \ supportIn G (edgeResidual G x y) c :=
      fun _ h => E.interior (P.interval_subset_interior hj (by omega) (hQS h))
    have hdout : d ∉ Q.support := fun h =>
      attachment_outside_residual (edgeLeft_attachment hd) (hQM h).1
    have hcout : c ∉ Q.support := fun h =>
      attachment_outside_residual (edgeCommon_attachment E.common) (hQM h).1
    have hsout : s ∉ Q.support := fun h => (hQM h).2 hs
    have hds : d≠s := fun he =>
      attachment_outside_residual (edgeLeft_attachment hd) (he.symm ▸ hs.2)
    have hOdd := path_even_closure_odd hG Q (by omega) hdc hs.1 hds hsd
      hdout hcout hsout
      (by
        intro z hz
        obtain ⟨r,hjr,hri,her⟩ := hQS hz
        constructor
        · intro h
          have hr := (hprefix r (by omega) (by omega)).1 (her.symm ▸ h.symm)
          exact her.symm.trans (congrArg P.vertexAt (by omega : r=j))
        · intro h
          exact h.symm ▸ hdj.symm)
      (by
        intro z hz
        obtain ⟨r,hjr,hri,her⟩ := hQS hz
        constructor
        · intro h
          have hr := (hbounds r (by omega) (her.symm ▸ h.symm)).1
          exact her.symm.trans (congrArg P.vertexAt (by omega : r=i))
        · intro h
          exact h.symm ▸ hsi.symm)
      (fun z hz h => (hQM hz).2 ⟨h.symm,(hQM hz).1⟩)
    omega
  refine ⟨hsub,?_⟩
  intro h
  exact (E.interior hw).2 (h ⟨hdw,hPM hw⟩)

/-- The clean connector exists by properness and the clean-component
lemma.

Manuscript statement: `lem:uniform-incidence`.
-/
theorem EdgeCounterexampleData.adjacent_common_support_strict {x y d c : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : G.IsClique (edgeLeft G x y))
    (hd : d ∈ edgeLeft G x y) (hc : c ∈ edgeCommon G x y)
    (hdc : G.Adj d c) :
    supportIn G (edgeResidual G x y) c ⊂ supportIn G (edgeResidual G x y) d := by
  obtain ⟨m,hm,hcm⟩ := D.properSupport c (edgeCommon_attachment hc)
  obtain ⟨T,E,_⟩ := exists_support_component hm hcm
  obtain ⟨a,ha,b,hb,hca,hcb,P,hP⟩ := D.exists_clean_connector hG hsmall hbad hc E
  let C : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P :=
    ⟨ha,hb,hc,hca,hcb,hP.trans E.subset⟩
  exact C.adjacent_left_support_strict D hG hHole hbad hA hd hdc

end EvenHoleFreeGraphs
