module

public import EvenHoleFreeGraphs.Edge.UniformIncidence

/-! No covering exclusive pair. The argument works with
the all-claws-contain-the-deleted-vertex certificate, rather than
carrying two induced graphs through the comparison. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The support of `d` in `M` that is not in the support of `e`. -/
def pureSupport (G : SimpleGraph V) (M : Set V) (d e : V) : Set V :=
  supportIn G M d \ supportIn G M e

omit [Fintype V] in
/-- A vertex of the pure support of `d` against `e` lies in `M`, is adjacent to `d` and misses `e`. -/
theorem pureSupport_data {M : Set V} {d e u : V}
    (hu : u ∈ pureSupport G M d e) :
    u ∈ M ∧ G.Adj d u ∧ ¬ G.Adj e u :=
  ⟨hu.1.2,hu.1.1,fun h => hu.2 ⟨h,hu.1.2⟩⟩

omit [Fintype V] in
/-- Converse of `pureSupport_data`. -/
theorem pureSupport_intro {M : Set V} {d e u : V}
    (hu : u ∈ M) (hd : G.Adj d u) (he : ¬ G.Adj e u) :
    u ∈ pureSupport G M d e :=
  ⟨⟨hd,hu⟩,fun h => he h.1⟩

/-- The pure supports of the two exclusive endpoints are anticomplete. -/
theorem exclusive_pure_anticomplete {x y d e : V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hd : d ∈ edgeLeft G x y) (he : e ∈ edgeLeft G y x) :
    Anticomplete G (pureSupport G (edgeResidual G x y) d e)
      (pureSupport G (edgeResidual G x y) e d) := by
  intro u hu v hv huv
  obtain ⟨huM,hdu,heu⟩ := pureSupport_data hu
  obtain ⟨hvM,hev,hdv⟩ := pureSupport_data hv
  exact hdv (exclusive_neighbor_preserved hG hHole hxy hbad
    huM hvM he hd hdu.symm huv hev.symm (fun h => heu h.symm)).symm

/-- A crossing attachment on the left covers the entire left
pure-support region. No covering-pair hypothesis is needed. -/
theorem crossing_left_complete {x y d e z v : V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hd : d ∈ edgeLeft G x y) (he : e ∈ edgeLeft G y x)
    (hz : z ∈ edgeLeft G x y)
    (hv : v ∈ pureSupport G (edgeResidual G x y) e d) (hzv : G.Adj z v) :
    ∀ u ∈ pureSupport G (edgeResidual G x y) d e, G.Adj z u := by
  intro u hu
  obtain ⟨huM,hdu,heu⟩ := pureSupport_data hu
  obtain ⟨hvM,hev,hdv⟩ := pureSupport_data hv
  rcases exclusive_two_edge_dominates hG hHole hxy hbad hz he hvM hzv hev.symm u huM
    with h|h|h|h
  · exact False.elim (heu (h.symm ▸ hev))
  · exact h.symm
  · exact False.elim (exclusive_pure_anticomplete hG hHole hxy hbad hd he u hu v hv h)
  · exact False.elim (heu h.symm)

/-- Crossings on both sides give a square. -/
theorem covering_pair_one_sided {x y d e : V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hd : d ∈ edgeLeft G x y) (he : e ∈ edgeLeft G y x) :
    Anticomplete G (edgeLeft G y x) (pureSupport G (edgeResidual G x y) d e) ∨
      Anticomplete G (edgeLeft G x y) (pureSupport G (edgeResidual G x y) e d) := by
  classical
  by_cases h : Anticomplete G (edgeLeft G y x) (pureSupport G (edgeResidual G x y) d e)
  · exact Or.inl h
  · right
    intro z hz v hv hzv
    have hex : ∃ w ∈ edgeLeft G y x, ∃ u ∈ pureSupport G (edgeResidual G x y) d e, G.Adj w u := by
      by_contra hn
      exact h (fun w hw u hu hwu => hn ⟨w,hw,u,hu,hwu⟩)
    obtain ⟨w,hw,u,hu,hwu⟩ := hex
    have hzu := crossing_left_complete hG hHole hxy hbad hd he hz hv hzv u hu
    have eq := edgeResidual_symm (G:=G) x y
    have hwv := crossing_left_complete hG hHole hxy.symm
      (fun m hm => hbad m (eq.symm ▸ hm)) he hd hw
      (show u ∈ pureSupport G (edgeResidual G y x) d e from eq ▸ hu) hwu v
      (show v ∈ pureSupport G (edgeResidual G y x) e d from eq ▸ hv)
    exact squareFree_of_evenHoleFree hG z u w v
      (fun h => hw.2.2 (h ▸ hz.2.1))
      (fun h => (pureSupport_data hu).2.2 (h.symm ▸ (pureSupport_data hv).2.1))
      hzu hwu.symm hwv hzv.symm
      (edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) hxy z hz w hw)
      (exclusive_pure_anticomplete hG hHole hxy hbad hd he u hu v hv)

/-- At a deletion-critical vertex for d, the two other leaves
must be in the opposite pure-support region or the opposite
exclusive side, and at least one is in the pure region. -/
theorem covering_deletion_pair {x y d e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hd : d ∈ edgeLeft G x y) (_he : e ∈ edgeLeft G y x)
    (hcover : edgeResidual G x y ⊆ supportIn G (edgeResidual G x y) d ∪
      supportIn G (edgeResidual G x y) e) :
    ∃ m ∈ edgeResidual G x y, ∃ r ∈ pureSupport G (edgeResidual G x y) e d,
      ∃ s ∈ pureSupport G (edgeResidual G x y) e d ∪ edgeLeft G y x,
        ClawAt G m d r s ∧
        ∀ a b c, ClawAt G m a b c → a=d ∨ b=d ∨ c=d := by
  obtain ⟨m,hm,_,hmd,⟨b,c,hcl⟩,hall⟩ := deletion_claw_witness hG hsmall
    (Or.inr (adjacent_pair_protector D.edge)) ⟨x,Or.inl rfl⟩
    (adjacent_pair_connected D.edge) hbad hd.1
    (by
      obtain ⟨z,hz⟩ := D.nonempty
      exact ⟨z,hz,fun h => attachment_outside_residual (edgeLeft_attachment hd)
        ((show z=d from h) ▸ hz)⟩)
  have leaves (r : V) (hmr : G.Adj m r) (hrd : r≠d) (hnrd : ¬ G.Adj d r) :
      r ∈ pureSupport G (edgeResidual G x y) e d ∪ edgeLeft G y x := by
    have hrQ : r ∉ ({x,y} : Set V) := fun h => hm.2 r h hmr
    rcases edge_exterior_cases hrQ with hrM|hrA|hrB|hrC
    · rcases hcover hrM with hr|hr
      · exact False.elim (hnrd hr.1)
      · exact Or.inl (pureSupport_intro hrM hr.1 hnrd)
    · exact False.elim (hnrd (hA hd hrA hrd.symm))
    · exact Or.inr hrB
    · exact False.elim (hnrd (shared_protector_adj (squareFree_of_evenHoleFree hG)
        hm (Or.inl rfl) hrd.symm hd.2.1 hrC.2.1 hmd.symm hmr.symm))
  have finish {r s : V} (h : ClawAt G m d r s) :
      ∃ r ∈ pureSupport G (edgeResidual G x y) e d,
        ∃ s ∈ pureSupport G (edgeResidual G x y) e d ∪ edgeLeft G y x,
          ClawAt G m d r s ∧
          ∀ a b c, ClawAt G m a b c → a=d ∨ b=d ∨ c=d := by
    have hcl₀ := h
    obtain ⟨hdr,hds,hrs,_,hmr,hms,hnr,hns,hnrs⟩ := h
    have hr := leaves r hmr hdr.symm hnr
    have hs := leaves s hms hds.symm hns
    rcases hr with hr|hr
    · exact ⟨r,hr,s,hs,hcl₀,hall⟩
    · rcases hs with hs|hs
      · exact ⟨s,hs,r,Or.inr hr,
          ⟨hds,hdr,hrs.symm,hmd,hms,hmr,hns,hnr,fun h => hnrs h.symm⟩,hall⟩
      · exact False.elim (hnrs (hB hr hs hrs))
  exact ⟨m,hm,finish hcl⟩

/-- One oriented comparison of the two deletion claws. The
opposite orientation follows by swapping the protector. -/
theorem covering_pair_oriented_impossible {x y d e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hd : d ∈ edgeLeft G x y) (he : e ∈ edgeLeft G y x)
    (hcover : edgeResidual G x y ⊆ supportIn G (edgeResidual G x y) d ∪
      supportIn G (edgeResidual G x y) e)
    (hBX : Anticomplete G (edgeLeft G y x) (pureSupport G (edgeResidual G x y) d e)) :
    False := by
  classical
  let M := edgeResidual G x y
  let X := pureSupport G M d e
  let Y := pureSupport G M e d
  let W := supportIn G M d ∩ supportIn G M e
  have eq := edgeResidual_symm (G:=G) x y
  have hbad' : ∀ m ∈ edgeResidual G y x, ¬ Bisimplicial G m :=
    fun m hm => hbad m (eq.symm ▸ hm)
  have D' := D.symm_data
  obtain ⟨m,hm,r,hr,s,hs,hcl,hall⟩ := covering_deletion_pair D hG hsmall hA hB hbad hd he hcover
  have hcover' : edgeResidual G y x ⊆ supportIn G (edgeResidual G y x) e ∪
      supportIn G (edgeResidual G y x) d := by
    rw [← eq,Set.union_comm]
    exact hcover
  obtain ⟨n,hn,p,hp,q,hq,hcl',hall'⟩ := covering_deletion_pair D' hG hsmall hB hA hbad' he hd hcover'
  rw [← eq] at hn hp hq
  have hcl₀ := hcl
  obtain ⟨hdr,hds,hrs,hmd,hmr,hms,hndr,hnds,hnrs⟩ := hcl
  obtain ⟨hep,heq,hpq,hne,hnp,hnq,hnep,hneq,hnpq⟩ := hcl'
  have hanti := exclusive_pure_anticomplete hG hHole D.edge hbad hd he
  have hmW : m ∈ W := by
    refine ⟨⟨hmd.symm,hm⟩,?_,hm⟩
    by_contra h
    exact hanti m (pureSupport_intro hm hmd.symm h) r hr hmr
  have hnW : n ∈ W := by
    refine ⟨⟨?_,hn⟩,hne.symm,hn⟩
    by_contra h
    exact hanti p hp n (pureSupport_intro hn hne.symm h) hnp.symm
  have hde : d≠e := fun h => he.2.2 (h ▸ hd.2.1)
  have hdeNo := edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) D.edge d hd e he
  -- The two independent leaf pairs are anticomplete. The leaf p
  -- is in X. Any other leaf in X misses Y and B as well. A leaf
  -- in A missing p cannot contact Y, by crossing completeness.
  have hcross (t : V) (ht : t ∈ X ∪ edgeLeft G x y)
      (htp : ¬ G.Adj t p) (z : V) (hz : z ∈ Y ∪ edgeLeft G y x) :
      ¬ G.Adj t z := by
    rcases ht with ht|ht <;> rcases hz with hz|hz
    · exact hanti t ht z hz
    · exact fun h => hBX z hz t ht h.symm
    · intro h
      exact htp (crossing_left_complete hG hHole D.edge hbad hd he ht hz h p hp)
    · exact edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) D.edge t ht z hz
  have hdis (t : V) (ht : t ∈ X ∪ edgeLeft G x y)
      (z : V) (hz : z ∈ Y ∪ edgeLeft G y x) : t ≠ z := by
    intro h
    subst z
    rcases ht with ht|ht <;> rcases hz with hz|hz
    · exact (pureSupport_data ht).2.2 (pureSupport_data hz).2.1
    · exact attachment_outside_residual (edgeRight_attachment hz) (pureSupport_data ht).1
    · exact attachment_outside_residual (edgeLeft_attachment ht) (pureSupport_data hz).1
    · exact hz.2.2 ht.2.1
  -- Any neighbour of m in the other leaf pair would give a claw
  -- at m avoiding d, since that pair is anticomplete to r,s.
  have hmiss (t : V) (ht : t ∈ X ∪ edgeLeft G x y)
      (htp : ¬ G.Adj t p) : ¬ G.Adj m t := by
    intro hmt
    have htd : t ≠ d := fun he => htp (he.symm ▸ (pureSupport_data hp).2.1)
    have h := hall t r s
      ⟨hdis t ht r (Or.inl hr),hdis t ht s hs,hrs,hmt,hmr,hms,
        hcross t ht htp r (Or.inl hr),hcross t ht htp s hs,hnrs⟩
    exact h.elim htd (fun h => h.elim hdr.symm hds.symm)
  have hmp := hmiss p (Or.inl hp) (fun h => G.irrefl h)
  have hmq := hmiss q hq (fun h => hnpq h.symm)
  -- Since n sees p and m misses p, the two overlap vertices
  -- are distinct, hence adjacent. The claw m,p,q at n avoids e.
  have hmn : m ≠ n := fun h => hmp (h.symm ▸ hnp)
  have hmnAdj : G.Adj m n :=
    common_neighbors_clique_of_squareFree (squareFree_of_evenHoleFree hG) hde hdeNo
      ⟨hmW.1.1,hmW.2.1⟩ ⟨hnW.1.1,hnW.2.1⟩ hmn
  have hmp' : m≠p := fun h => (pureSupport_data hp).2.2 (h ▸ hmW.2.1)
  have hmq' : m≠q := by
    intro h
    rcases hq with hq|hq
    · exact (pureSupport_data hq).2.2 (h ▸ hmW.2.1)
    · exact attachment_outside_residual (edgeLeft_attachment hq) (h ▸ hm)
  have hme : m≠e := fun h => attachment_outside_residual (edgeRight_attachment he) (h ▸ hm)
  have h := hall' m p q ⟨hmp',hmq',hpq,hmnAdj.symm,hnp,hnq,hmp,hmq,hnpq⟩
  exact h.elim hme (fun h => h.elim hep.symm heq.symm)

/-- No opposite exclusive pair covers M.

Manuscript statement: `lem:no-covering-pair`.
-/
theorem EdgeCounterexampleData.no_covering_pair {x y d e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hd : d ∈ edgeLeft G x y) (he : e ∈ edgeLeft G y x) :
    ¬ edgeResidual G x y ⊆ supportIn G (edgeResidual G x y) d ∪
      supportIn G (edgeResidual G x y) e := by
  intro hcover
  rcases covering_pair_one_sided hG hHole D.edge hbad hd he with h|h
  · exact covering_pair_oriented_impossible D hG hsmall hHole hA hB hbad hd he hcover h
  · have eq := edgeResidual_symm (G:=G) x y
    have hbad' : ∀ m ∈ edgeResidual G y x, ¬ Bisimplicial G m :=
      fun m hm => hbad m (eq.symm ▸ hm)
    have D' := D.symm_data
    apply covering_pair_oriented_impossible D' hG hsmall hHole hB hA hbad' he hd
    · rw [← eq,Set.union_comm]
      exact hcover
    · rw [← eq]
      exact h

/-- If a common attachment sees both exclusive sides, deletion
of that attachment forces a covering pair. An ordinary bisimplicial
witness in the deletion suffices; no minimum-degree choice is needed.

Manuscript statement: `cor:one-sided`.
-/
theorem EdgeCounterexampleData.common_one_sided {x y c d e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommon G x y)
    (hd : d ∈ edgeLeft G x y) (he : e ∈ edgeLeft G y x)
    (hdc : G.Adj d c) (hec : G.Adj e c) : False := by
  have hSd := D.adjacent_common_support_strict hG hsmall hHole hbad hA hd hc hdc
  have eq := edgeResidual_symm (G:=G) x y
  have hc' : c ∈ edgeCommon G y x := edgeCommon_symm (G:=G) x y ▸ hc
  have hbad' : ∀ m ∈ edgeResidual G y x, ¬ Bisimplicial G m :=
    fun m hm => hbad m (eq.symm ▸ hm)
  have D' := D.symm_data
  have hSe := D'.adjacent_common_support_strict hG hsmall hHole hbad' hB he hc' hec
  rw [← eq] at hSe
  classical
  let S : Set V := {v | v ≠ c}
  let : Fintype S := Fintype.ofFinite S
  have hQS : ({x,y} : Set V) ⊆ S := fun q hq h => hc.1 (h ▸ hq)
  have hnd : (S ∩ edgeResidual G x y).Nonempty := by
    obtain ⟨m,hm⟩ := D.nonempty
    exact ⟨m,fun h => attachment_outside_residual (edgeCommon_attachment hc)
      ((show m=c from h) ▸ hm),hm⟩
  obtain ⟨f',hf',hgood⟩ := exists_restricted_witness hG hsmall
    (Or.inr (adjacent_pair_protector D.edge)) hQS ⟨c,fun h => h rfl⟩ hnd
  let f : V := f'
  have hf : f ∈ edgeResidual G x y := hf'
  have hfc : G.Adj f c := by
    by_contra hn
    apply hbad f hf (bisimplicial_of_induce ?_ hgood)
    intro t ht h
    exact hn (h ▸ ht)
  have hfd := (hSd.1 ⟨hfc.symm,hf⟩).1
  have hfe := (hSe.1 ⟨hfc.symm,hf⟩).1
  apply D.no_covering_pair hG hsmall hHole hA hB hbad hd he
  intro m hm
  by_contra hn
  have hmd : ¬ G.Adj m d := fun h => hn (Or.inl ⟨h.symm,hm⟩)
  have hme : ¬ G.Adj m e := fun h => hn (Or.inr ⟨h.symm,hm⟩)
  have hmf : m≠f := fun h => hmd (h.symm ▸ hfd.symm)
  have hdom := exclusive_two_edge_dominates hG hHole D.edge hbad hd he hf hfd hfe.symm m hm
  have hmfAdj : G.Adj m f := by
    rcases hdom with h|h|h|h
    · exact False.elim (hmf h)
    · exact False.elim (hmd h)
    · exact h
    · exact False.elim (hme h)
  have hde : d≠e := fun h => he.2.2 (h ▸ hd.2.1)
  have hdm : d≠m := fun h => attachment_outside_residual (edgeLeft_attachment hd) (h.symm ▸ hm)
  have hem : e≠m := fun h => attachment_outside_residual (edgeRight_attachment he) (h.symm ▸ hm)
  let d' : S := ⟨d,fun h => hd.2.2 (h.symm ▸ hc.2.2)⟩
  let e' : S := ⟨e,fun h => he.2.2 (h.symm ▸ hc.2.1)⟩
  let m' : S := ⟨m,fun h => attachment_outside_residual
    (edgeCommon_attachment hc) (h ▸ hm)⟩
  have hcl : ClawAt (G.induce S) f' d' e' m' :=
    ⟨fun h => hde (congrArg Subtype.val h),
      fun h => hdm (congrArg Subtype.val h),
      fun h => hem (congrArg Subtype.val h),
      hfd.symm,hfe.symm,hmfAdj.symm,
      edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) D.edge d hd e he,
      fun h => hmd h.symm,fun h => hme h.symm⟩
  exact not_bisimplicial_of_claw hcl hgood

/-- The residual vertices with a contact in the left exclusive family. -/
def edgeTotalSupport (G : SimpleGraph V) (x y : V) : Set V :=
  {m | m ∈ edgeResidual G x y ∧ HasContact G m (edgeLeft G x y)}

/-- Common vertices with a contact in the left exclusive family. -/
def edgeCommonOriented (G : SimpleGraph V) (x y : V) : Set V :=
  {c | c ∈ edgeCommon G x y ∧ HasContact G c (edgeLeft G x y)}

/-- Common vertices with no contact in either exclusive family. -/
def edgeCommonNeutral (G : SimpleGraph V) (x y : V) : Set V :=
  {c | c ∈ edgeCommon G x y ∧ ¬ HasContact G c (edgeLeft G x y) ∧
    ¬ HasContact G c (edgeLeft G y x)}

/-- A common support either lies in the total support of one
exclusive side, disjoint from the opposite side, or misses both. -/
theorem EdgeCounterexampleData.common_orientation {x y c : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommon G x y) :
    (c ∈ edgeCommonOriented G x y ∧
      supportIn G (edgeResidual G x y) c ⊆ edgeTotalSupport G x y ∧
      Disjoint (supportIn G (edgeResidual G x y) c) (edgeTotalSupport G y x)) ∨
    (c ∈ edgeCommonOriented G y x ∧
      supportIn G (edgeResidual G x y) c ⊆ edgeTotalSupport G y x ∧
      Disjoint (supportIn G (edgeResidual G x y) c) (edgeTotalSupport G x y)) ∨
    (c ∈ edgeCommonNeutral G x y ∧
      Disjoint (supportIn G (edgeResidual G x y) c)
        (edgeTotalSupport G x y ∪ edgeTotalSupport G y x)) := by
  classical
  have eq := edgeResidual_symm (G:=G) x y
  have hc' : c ∈ edgeCommon G y x := edgeCommon_symm (G:=G) x y ▸ hc
  have hbad' : ∀ m ∈ edgeResidual G y x, ¬ Bisimplicial G m :=
    fun m hm => hbad m (eq.symm ▸ hm)
  have D' := D.symm_data
  have hleft (hn : ¬ HasContact G c (edgeLeft G x y)) :
      Disjoint (supportIn G (edgeResidual G x y) c) (edgeTotalSupport G x y) := by
    apply Set.disjoint_left.mpr
    intro m hm ht
    obtain ⟨a,ha,hma⟩ := ht.2
    exact Set.disjoint_left.mp
      (exclusive_common_disjoint (squareFree_of_evenHoleFree hG) ha hc
        (fun h => hn ⟨a,ha,h.symm⟩)) ⟨hma.symm,hm.2⟩ hm
  have hright (hn : ¬ HasContact G c (edgeLeft G y x)) :
      Disjoint (supportIn G (edgeResidual G x y) c) (edgeTotalSupport G y x) := by
    apply Set.disjoint_left.mpr
    intro m hm ht
    obtain ⟨b,hb,hmb⟩ := ht.2
    exact Set.disjoint_left.mp
      (exclusive_common_disjoint (squareFree_of_evenHoleFree hG) hb hc'
        (fun h => hn ⟨b,hb,h.symm⟩)) ⟨hmb.symm,ht.1⟩ ⟨hm.1,ht.1⟩
  by_cases ha : HasContact G c (edgeLeft G x y)
  · obtain ⟨d,hd,hcd⟩ := ha
    have hSd := D.adjacent_common_support_strict hG hsmall hHole hbad hA hd hc hcd.symm
    refine Or.inl ⟨⟨hc,d,hd,hcd⟩,?_,hright ?_⟩
    · intro m hm
      exact ⟨hm.2,d,hd,(hSd.1 hm).1.symm⟩
    · rintro ⟨e,he,hce⟩
      exact D.common_one_sided hG hsmall hHole hA hB hbad hc hd he hcd.symm hce.symm
  · by_cases hb : HasContact G c (edgeLeft G y x)
    · obtain ⟨e,he,hce⟩ := hb
      have hSe := D'.adjacent_common_support_strict hG hsmall hHole hbad' hB he hc' hce.symm
      refine Or.inr (Or.inl ⟨⟨hc',e,he,hce⟩,?_,hleft ha⟩)
      intro m hm
      have hm' : m ∈ supportIn G (edgeResidual G y x) c := ⟨hm.1,eq ▸ hm.2⟩
      exact ⟨hm'.2,e,he,(hSe.1 hm').1.symm⟩
    · refine Or.inr (Or.inr ⟨⟨hc,ha,hb⟩,?_⟩)
      apply Set.disjoint_left.mpr
      intro m hm ht
      exact ht.elim (Set.disjoint_left.mp (hleft ha) hm)
        (Set.disjoint_left.mp (hright hb) hm)


end EvenHoleFreeGraphs
