module

public import EvenHoleFreeGraphs.Edge.CommonConnectorFinish

/-! Neutral pairs are complete to the exclusive supports. Localizing
at one support vertex and its common attachment excludes common nonedges. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A vertex in the left total support cannot distinguish the
two support vertices. The six-hole is k-s-t-e-x-a-k. -/
theorem NeutralSupportPair.left_sees_t_of_sees_s {x y c e s t k : V}
    (P : NeutralSupportPair G x y c e s t) (hG : EvenHoleFree G)
    (hk : k ∈ edgeTotalSupport G x y) (hks : G.Adj k s) : G.Adj k t := by
  classical
  by_contra hkt
  obtain ⟨a,ha,hka⟩ := hk.2
  have hsa : ¬ G.Adj s a := fun h =>
    neutral_support_misses_left hG P.commonC P.supportS ⟨a,ha,h⟩
  have hta : ¬ G.Adj t a := fun h =>
    neutral_support_misses_left hG P.commonE P.supportT ⟨a,ha,h⟩
  have hke : ¬ G.Adj k e := fun h =>
    neutral_support_misses_left hG P.commonE ⟨h.symm,hk.1⟩ ⟨a,ha,hka⟩
  have hea : ¬ G.Adj e a := fun h => P.commonE.2.1 ⟨a,ha,h⟩
  have hnot (v : V) (hv : v ∈ edgeResidual G x y) (z : V)
      (hz : z ∈ attachments G ({x,y} : Set V)) : v≠z := fun h =>
    attachment_outside_residual hz (h ▸ hv)
  exact two_coordinate_six_hole_impossible (hG 3 (by decide))
    (hnot k hk.1 e (edgeCommon_attachment P.commonE.1))
    P.joined.ne (fun h => ha.1 (Or.inl h))
    hks P.supportT.1 hka P.commonE.1.2.1 P.joined ha.2.1
    hke hkt P.eMissesS (edgeResidual_data hk.1).2.2.1 hea
    hsa (edgeResidual_data P.supportS.2).2.2.1
    hta (edgeResidual_data P.supportT.2).2.2.1
    ⟨hks.ne,fun h => hta (h ▸ hka),
      hnot k hk.1 a (edgeLeft_attachment ha),(edgeResidual_data hk.1).1,
      (hnot s P.supportS.2 e (edgeCommon_attachment P.commonE.1)).symm,
      (hnot t P.supportT.2 e (edgeCommon_attachment P.commonE.1)).symm,
      fun h => ha.2.2 (h ▸ P.commonE.1.2.2),P.commonE.1.2.1.ne,
      hnot s P.supportS.2 a (edgeLeft_attachment ha),(edgeResidual_data P.supportS.2).1,
      hnot t P.supportT.2 a (edgeLeft_attachment ha),(edgeResidual_data P.supportT.2).1⟩

omit [Fintype V] in
/-- Every member of either total exclusive support sees both
vertices of the neutral pair. -/
theorem NeutralSupportPair.left_complete_pair {x y c e s t : V}
    (P : NeutralSupportPair G x y c e s t) (hG : EvenHoleFree G)
    (hdom : ∀ v ∈ edgeResidual G x y, v=s ∨ v=t ∨ G.Adj v s ∨ G.Adj v t) :
    ∀ k ∈ edgeTotalSupport G x y, G.Adj k s ∧ G.Adj k t := by
  intro k hk
  have hks : k≠s := fun h =>
    neutral_support_misses_left hG P.commonC P.supportS (h ▸ hk.2)
  have hkt : k≠t := fun h =>
    neutral_support_misses_left hG P.commonE P.supportT (h ▸ hk.2)
  rcases hdom k hk.1 with h|h|h|h
  · exact False.elim (hks h)
  · exact False.elim (hkt h)
  · exact ⟨h,P.left_sees_t_of_sees_s hG hk h⟩
  · exact ⟨P.swap.left_sees_t_of_sees_s hG hk h,h⟩

omit [Fintype V] in
/-- Every member of the right total support sees both vertices of the neutral pair. -/
theorem NeutralSupportPair.right_complete_pair {x y c e s t : V}
    (P : NeutralSupportPair G x y c e s t) (hG : EvenHoleFree G)
    (hdom : ∀ v ∈ edgeResidual G x y, v=s ∨ v=t ∨ G.Adj v s ∨ G.Adj v t) :
    ∀ k ∈ edgeTotalSupport G y x, G.Adj k s ∧ G.Adj k t :=
  P.symm_protector.left_complete_pair hG
    (fun m hm => hdom m (edgeResidual_symm (G:=G) y x ▸ hm))

/-- If a neutral residual vertex is complete to the two exclusive
support unions, every other residual vertex it misses must contact
at least one of those unions. Otherwise a path through one support
vertex on either side and the complete vertex contradicts domination.

Manuscript proof: `lem:common-clique`.
-/
theorem residual_missed_by_complete_support_has_contact {x y s v : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hs : s ∈ edgeResidual G x y)
    (hleft : ∀ k ∈ edgeTotalSupport G x y, G.Adj k s)
    (hright : ∀ k ∈ edgeTotalSupport G y x, G.Adj k s)
    (hv : v ∈ edgeResidual G x y) (hne : v ≠ s)
    (hmiss : ¬ G.Adj v s) :
    HasContact G v (edgeTotalSupport G x y) ∨
      HasContact G v (edgeTotalSupport G y x) := by
  classical
  by_contra hn
  obtain ⟨a,ha⟩ := D.leftNonempty
  obtain ⟨b,hb⟩ := D.rightNonempty
  obtain ⟨p,hp,hap⟩ := D.effective a (edgeLeft_attachment ha)
  obtain ⟨q,hq,hbq⟩ := D.effective b (edgeRight_attachment hb)
  have hpA : p ∈ edgeTotalSupport G x y := ⟨hp,a,ha,hap.symm⟩
  have hqB : q ∈ edgeTotalSupport G y x :=
    ⟨edgeResidual_symm (G:=G) x y ▸ hq,b,hb,hbq.symm⟩
  let T : Set V := {q,p,s}
  have hTc : CutConnected G T :=
    ((cutConnected_singleton (G:=G) s).insert_contact
      (show HasContact G p ({s} : Set V) from ⟨s,rfl,hleft p hpA⟩)).insert_contact
        (show HasContact G q ({p,s} : Set V) from ⟨s,Or.inr rfl,hright q hqB⟩)
  have hTM : T ⊆ edgeResidual G x y := by
    rintro z (rfl|rfl|rfl)
    · exact hq
    · exact hp
    · exact hs
  have hvA : ¬ HasContact G v (edgeLeft G x y) :=
    fun h => hmiss (hleft v ⟨hv,h⟩)
  have hvB : ¬ HasContact G v (edgeLeft G y x) :=
    fun h => hmiss (hright v ⟨edgeResidual_symm (G:=G) x y ▸ hv,h⟩)
  have hvT : v ∉ T := by
    rintro (h|h|h)
    · exact hmiss (h.symm ▸ hright q hqB)
    · exact hmiss (h.symm ▸ hleft p hpA)
    · exact hne h
  have hvMiss : ¬ HasContact G v T := by
    rintro ⟨z,(rfl|rfl|rfl),h⟩
    · exact hn (Or.inr ⟨_,hqB,h⟩)
    · exact hn (Or.inl ⟨_,hpA,h⟩)
    · exact hmiss h
  rcases neutral_missed_region_misses_side hG hHole D.edge hbad
    hTM hTc hv hvA hvB hvT hvMiss with h|h
  · exact h a ha p (Or.inr (Or.inl rfl)) hap
  · exact h b hb q (Or.inl rfl) hbq

/-- The common attachments form a clique.

Manuscript statement: `lem:common-clique`.
-/
theorem EdgeCounterexampleData.common_clique {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    G.IsClique (edgeCommon G x y) := by
  classical
  intro c hc e he hne
  by_contra hno
  obtain ⟨s,t,P,hdom⟩ := D.exists_shortest_neutral_pair hG hsmall hHole hA hB hbad hc he hne hno
  have hleft := P.left_complete_pair hG hdom
  have hright := P.right_complete_pair hG hdom
  let R : Set V := {v | v ∈ edgeResidual G x y ∧ v≠s ∧ ¬ G.Adj v s}
  have hRn : R.Nonempty := by
    by_contra hn
    apply D.no_universal_residual hG hsmall hHole hbad
    refine ⟨s,P.supportS.2,?_⟩
    intro v hv hvs
    by_contra hsv
    exact hn ⟨v,hv,hvs,fun h => hsv h.symm⟩
  obtain ⟨v,hv⟩ := hRn
  obtain ⟨E,F,_⟩ := exists_region_component (G:=G) hv
  have hEM : E ⊆ edgeResidual G x y := fun _ h => (F.subset h).1
  have hneutralA (w : V) (hw : w ∈ E) : ¬ HasContact G w (edgeLeft G x y) :=
    fun h => (F.subset hw).2.2 (hleft w ⟨hEM hw,h⟩).1
  have hneutralB (w : V) (hw : w ∈ E) : ¬ HasContact G w (edgeLeft G y x) :=
    fun h => (F.subset hw).2.2 (hright w ⟨edgeResidual_symm (G:=G) x y ▸ hEM hw,h⟩).1
  have hEQ : E ⊆ antineighborhood G ({c,s} : Set V) := by
    intro w hw
    have hwc : ¬ G.Adj w c := by
      intro h
      exact (F.subset hw).2.2 (D.common_support_clique hG hsmall hHole hbad hc
        ⟨h.symm,hEM hw⟩ P.supportS (F.subset hw).2.1)
    refine ⟨?_,?_⟩
    · rintro (h|h)
      · exact attachment_outside_residual (edgeCommon_attachment hc) (h ▸ hEM hw)
      · exact (F.subset hw).2.1 h
    · rintro z (h|h)
      · exact h.symm ▸ hwc
      · exact h.symm ▸ (F.subset hw).2.2
  have hboundary : ∀ z, z∉E → HasContact G z E →
      z ∈ ({c,s} : Set V) ∨ HasContact G z ({c,s} : Set V) := by
    intro z hz ⟨w,hw,hzw⟩
    have hzQ : z ∉ ({x,y} : Set V) := fun h => (hEM hw).2 z h hzw.symm
    rcases edge_exterior_cases hzQ with hm|ha|hb|hh
    · by_cases hzs : z=s
      · exact Or.inl (Or.inr hzs)
      · by_cases had : G.Adj z s
        · exact Or.inr ⟨s,Or.inr rfl,had⟩
        · exact False.elim (hz (F.closed w hw z ⟨hm,hzs,had⟩ hzw.symm))
    · exact False.elim (hneutralA w hw ⟨z,ha,hzw.symm⟩)
    · exact False.elim (hneutralB w hw ⟨z,hb,hzw.symm⟩)
    · by_cases hzc : z=c
      · exact Or.inl (Or.inl hzc)
      · by_cases had : G.Adj z c
        · exact Or.inr ⟨c,Or.inl rfl,had⟩
        · have hncz : ¬ G.Adj c z := fun h => had h.symm
          obtain ⟨hc₀,hz₀⟩ := D.common_nonedge_neutral_direct hG hsmall hHole hA hB hbad
            hc hh (Ne.symm hzc) hncz
          have hwS : w ∈ supportIn G (edgeResidual G x y) z := ⟨hzw,hEM hw⟩
          rcases residual_missed_by_complete_support_has_contact D hG hHole hbad
              P.supportS.2 (fun k hk => (hleft k hk).1)
              (fun k hk => (hright k hk).1) (hEM hw)
              (F.subset hw).2.1 (F.subset hw).2.2
            with h|h
          · obtain ⟨k,hk,hwk⟩ := h
            exact False.elim (neutral_nonedge_shared_exclusive_impossible hG hc₀ hz₀
              (Ne.symm hzc) hncz P.supportS hwS (F.subset hw).2.1.symm
              (fun h => (F.subset hw).2.2 h.symm) hk (hleft k hk).1 hwk.symm)
          · obtain ⟨k,hk,hwk⟩ := h
            have hs' : s ∈ supportIn G (edgeResidual G y x) c :=
              ⟨P.supportS.1,edgeResidual_symm (G:=G) x y ▸ P.supportS.2⟩
            have hw' : w ∈ supportIn G (edgeResidual G y x) z :=
              ⟨hwS.1,edgeResidual_symm (G:=G) x y ▸ hwS.2⟩
            exact False.elim (neutral_nonedge_shared_exclusive_impossible hG
              (neutral_common_symm hc₀) (neutral_common_symm hz₀)
              (Ne.symm hzc) hncz hs' hw' (F.subset hw).2.1.symm
              (fun h => (F.subset hw).2.2 h.symm) hk (hright k hk).1 hwk.symm)
  have hxQ : x ∉ ({c,s} : Set V) := by
    rintro (h|h)
    · exact hc.1 (Or.inl h.symm)
    · exact (edgeResidual_data P.supportS.2).1 h.symm
  have hxE : x ∉ E := fun h => (edgeResidual_data (hEM h)).1 rfl
  have hxN : ¬ HasContact G x E := by
    rintro ⟨w,hw,hxw⟩
    exact (edgeResidual_data (hEM hw)).2.2.1 hxw.symm
  obtain ⟨w,hw,hgood⟩ := exists_bisimplicial_of_local_protector hG hsmall
    (Or.inr (adjacent_pair_protector P.supportS.1)) F.nonempty hEQ hboundary
    ⟨x,hxQ,hxE,hxN⟩
  exact hbad w (hEM hw) hgood


end EvenHoleFreeGraphs
