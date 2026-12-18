module

public import EvenHoleFreeGraphs.Edge.NoCoveringPair

/-! Oriented common supports are absorbed, together with their
residual neighbourhoods, into every adjacent exclusive support.
Consequently maximal exclusive supports contain every support of
the corresponding oriented common family. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The proof of absorption uses one component outside the
exclusive support. The same path has opposite required parity
when prefixed by d and when closed through c,y.

Manuscript statement: `lem:absorption`.
-/
theorem EdgeCounterexampleData.oriented_support_absorption {x y c d s : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommon G x y) (hd : d ∈ edgeLeft G x y) (hdc : G.Adj d c)
    (hs : s ∈ supportIn G (edgeResidual G x y) c) :
    closedNeighborhood G s ∩ edgeResidual G x y ⊆
      supportIn G (edgeResidual G x y) d := by
  classical
  have hsub := (D.adjacent_common_support_strict hG hsmall hHole hbad hA hd hc hdc).1
  have hds := (hsub hs).1
  intro t ht
  refine ⟨?_,ht.2⟩
  by_contra hdt
  have hst : G.Adj s t := ht.1.resolve_left (fun he => hdt (he.symm ▸ hds))
  obtain ⟨T,E,htT⟩ := exists_support_component ht.2 hdt
  obtain ⟨b,hb,hbT⟩ := D.exclusive_component_contact hG hsmall hbad hd E
  have hbc : ¬ G.Adj b c :=
    fun h => D.common_one_sided hG hsmall hHole hA hB hbad hc hd hb hdc h
  have hbs : ¬ G.Adj b s := by
    intro h
    exact hbc (shared_protector_adj (squareFree_of_evenHoleFree hG)
      hs.2 (Or.inr rfl : y ∈ ({x,y} : Set V))
      (fun he => hb.2.2 (he.symm ▸ hc.2.1)) hb.2.1 hc.2.2 h hs.1)
  obtain ⟨P,hPI⟩ := exists_inducedPath_through E.connected
    (show HasContact G s T from ⟨t,htT,hst⟩) hbT
  have hPM : P.interior ⊆ edgeResidual G x y := fun _ h => (E.subset (hPI h)).1
  have hsb : s≠b := fun he =>
    attachment_outside_residual (edgeRight_attachment hb) (he ▸ hs.2)
  have hp := P.two_le_length hsb (fun h => hbs h.symm)
  have hdb := edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG)
    D.edge d hd b hb
  have hdout : d ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact attachment_outside_residual (edgeLeft_attachment hd) (he.symm ▸ hs.2)
    · exact hb.2.2 (he ▸ hd.2.1)
    · exact attachment_outside_residual (edgeLeft_attachment hd) (hPM he)
  obtain ⟨Q,hQL,hQI,_⟩ := P.prepend_with_regions (by omega) hdout hds
    (by
      intro z hz hne had
      rcases P.support_endpoint_or_interior hz with he|he|he
      · exact hne he
      · exact hdb (he ▸ had)
      · exact E.misses_center (hPI he) had) hPI
  have hQM : Q.interior ⊆ edgeResidual G x y := by
    intro z hz
    rcases hQI hz with he|he
    · exact he.symm ▸ hs.2
    · exact (E.subset he).1
  have hEven := (exclusive_connector_rule hG hHole D.edge hbad hb d hd Q hQM).1
  have hcout : c ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact attachment_outside_residual (edgeCommon_attachment hc) (he.symm ▸ hs.2)
    · exact hb.2.2 (he ▸ hc.2.1)
    · exact attachment_outside_residual (edgeCommon_attachment hc) (hPM he)
  have hyout : y ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact (edgeResidual_data hs.2).2.1 he.symm
    · exact hb.1 (Or.inl he.symm)
    · exact (edgeResidual_data (hPM he)).2.1 rfl
  have hPEven := path_odd_closure_even hG P (by omega) hc.2.2 hcout hyout
    (by
      intro z hz
      constructor
      · intro had
        rcases P.support_endpoint_or_interior hz with he|he|he
        · exact he
        · exact False.elim (hbc (he ▸ had))
        · exact False.elim (E.misses_center (hPI he)
            (hsub ⟨had.symm,hPM he⟩).1)
      · intro he
        exact he.symm ▸ hs.1.symm)
    (by
      intro z hz
      constructor
      · intro had
        rcases P.support_endpoint_or_interior hz with he|he|he
        · exact False.elim ((edgeResidual_data hs.2).2.2.2 (he ▸ had))
        · exact he
        · exact False.elim ((edgeResidual_data (hPM he)).2.2.2 had)
      · intro he
        exact he.symm ▸ hb.2.1)
  omega

/-- An exclusive attachment missing an oriented common attachment
has strictly smaller support than any exclusive attachment seeing it.

Manuscript statement: `lem:absorption`.
-/
theorem EdgeCounterexampleData.missed_oriented_support_strict {x y c d z : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommon G x y) (hd : d ∈ edgeLeft G x y)
    (hz : z ∈ edgeLeft G x y) (hdc : G.Adj d c) (hzc : ¬ G.Adj z c) :
    supportIn G (edgeResidual G x y) z ⊂ supportIn G (edgeResidual G x y) d := by
  classical
  have hsub := (D.adjacent_common_support_strict hG hsmall hHole hbad hA hd hc hdc).1
  have hdis := exclusive_common_disjoint (squareFree_of_evenHoleFree hG) hz hc hzc
  refine ⟨?_,?_⟩
  · intro t ht
    refine ⟨?_,ht.2⟩
    by_contra hdt
    obtain ⟨T,E,htT⟩ := exists_support_component ht.2 hdt
    obtain ⟨b,hb,hbT⟩ := D.exclusive_component_contact hG hsmall hbad hd E
    have hbc : ¬ G.Adj b c :=
      fun h => D.common_one_sided hG hsmall hHole hA hB hbad hc hd hb hdc h
    obtain ⟨P,hPI⟩ := exists_inducedPath_through E.connected
      (show HasContact G z T from ⟨t,htT,ht.1⟩) hbT
    let C : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P :=
      ⟨hz,hb,hc,fun h => hzc h.symm,fun h => hbc h.symm,by
        intro m hm
        have hmT := E.subset (hPI hm)
        exact ⟨hmT.1,fun h => hmT.2 (hsub h)⟩⟩
    obtain ⟨m,hm,hdm⟩ := C.adjacent_left_contacts D hG hHole hbad hA hd hdc
    exact E.misses_center (hPI hm) hdm
  · intro h
    obtain ⟨s,hs,hcs⟩ := D.effective c (edgeCommon_attachment hc)
    exact Set.disjoint_left.mp hdis (h (hsub ⟨hcs,hs⟩)) ⟨hcs,hs⟩

/-- Inclusion-maximality is the only property of a maximal
exclusive attachment needed by the oriented-support argument. -/
def MaximalExclusiveSupport (G : SimpleGraph V) (x y d : V) : Prop :=
  d ∈ edgeLeft G x y ∧
    ∀ z ∈ edgeLeft G x y, ¬ (supportIn G (edgeResidual G x y) d ⊂
      supportIn G (edgeResidual G x y) z)

/-- Every left vertex has its support contained in the support of some maximal exclusive vertex. -/
theorem exists_maximal_exclusive_extension {x y d : V}
    (hd : d ∈ edgeLeft G x y) :
    ∃ z, MaximalExclusiveSupport G x y z ∧
      supportIn G (edgeResidual G x y) d ⊆ supportIn G (edgeResidual G x y) z := by
  classical
  let S : Set V := {z | z ∈ edgeLeft G x y ∧
    supportIn G (edgeResidual G x y) d ⊆ supportIn G (edgeResidual G x y) z}
  have hn : S.toFinset.Nonempty := ⟨d,Set.mem_toFinset.mpr ⟨hd,Set.Subset.rfl⟩⟩
  obtain ⟨z,hz,hmax⟩ := exists_ncard_max_member hn
    (fun z => supportIn G (edgeResidual G x y) z)
  have hz' : z ∈ S := Set.mem_toFinset.mp hz
  refine ⟨z,⟨hz'.1,?_⟩,hz'.2⟩
  intro w hw hstrict
  have hw' : w ∈ S := ⟨hw,hz'.2.trans hstrict.1⟩
  have hle := hmax w (Set.mem_toFinset.mpr hw')
  have hlt := Set.ncard_lt_ncard hstrict (Set.toFinite _)
  omega

/-- A maximal exclusive vertex is adjacent to every oriented common vertex. -/
theorem EdgeCounterexampleData.maximal_exclusive_sees_oriented {x y c d : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommonOriented G x y)
    (hd : MaximalExclusiveSupport G x y d) : G.Adj d c := by
  classical
  by_contra hdc
  obtain ⟨z,hz,hcz⟩ := hc.2
  exact hd.2 z hz (D.missed_oriented_support_strict hG hsmall hHole
    hA hB hbad hc.1 hz hd.1 hcz.symm hdc)

/-- The support of an oriented common vertex lies in the support of a maximal exclusive vertex. -/
theorem EdgeCounterexampleData.maximal_exclusive_contains_oriented {x y c d : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommonOriented G x y)
    (hd : MaximalExclusiveSupport G x y d) :
    supportIn G (edgeResidual G x y) c ⊆ supportIn G (edgeResidual G x y) d :=
  (D.adjacent_common_support_strict hG hsmall hHole hbad hA hd.1 hc.1
    (D.maximal_exclusive_sees_oriented hG hsmall hHole hA hB hbad hc hd)).1

end EvenHoleFreeGraphs
