module

public import EvenHoleFreeGraphs.Edge.CommonConnector
public import EvenHoleFreeGraphs.Edge.CommonSupport
public import EvenHoleFreeGraphs.Core.SixHole

/-! A shortest connector between nonadjacent common attachments has
length three: the even bridge s-c-x-e-t forces adjacent support
vertices of the two attachments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Two neutral common nonneighbours cannot have nonadjacent
support vertices with a common neighbour in an exclusive support.
The six-hole is s-c-x-e-v-k-s. -/
theorem neutral_nonedge_shared_exclusive_impossible {x y c e s v k : V}
    (hG : EvenHoleFree G)
    (hc : c ∈ edgeCommonNeutral G x y) (he : e ∈ edgeCommonNeutral G x y)
    (hne : c≠e) (hno : ¬ G.Adj c e)
    (hs : s ∈ supportIn G (edgeResidual G x y) c)
    (hv : v ∈ supportIn G (edgeResidual G x y) e)
    (hsv : s≠v) (hmiss : ¬ G.Adj s v)
    (hk : k ∈ edgeTotalSupport G x y)
    (hks : G.Adj k s) (hkv : G.Adj k v) : False := by
  have hd := common_nonedge_disjoint (squareFree_of_evenHoleFree hG) hc.1 he.1 hne hno
  have hse : ¬ G.Adj s e := fun h => Set.disjoint_left.mp hd hs ⟨h.symm,hs.2⟩
  have hcv : ¬ G.Adj c v := fun h => Set.disjoint_left.mp hd ⟨h,hv.2⟩ hv
  have hck : ¬ G.Adj c k := fun h => neutral_support_misses_left hG hc ⟨h,hk.1⟩ hk.2
  have hek : ¬ G.Adj e k := fun h => neutral_support_misses_left hG he ⟨h,hk.1⟩ hk.2
  have hnot (w : V) (hw : w ∈ edgeResidual G x y) (z : V)
      (hz : z ∈ edgeCommon G x y) : w≠z := fun h =>
    attachment_outside_residual (edgeCommon_attachment hz) (h ▸ hw)
  exact two_coordinate_six_hole_impossible (m:=s) (n:=e) (i:=c) (i':=x) (j:=k) (j':=v) (hG 3 (by decide))
    (hnot s hs.2 e he.1) hc.1.2.1.ne hkv.ne
    hs.1.symm he.1.2.1 hks.symm hv.1 hc.1.2.1 hkv
    hse (edgeResidual_data hs.2).2.2.1 (fun h => hno h.symm)
    hmiss hek hck hcv
    (fun h => (edgeResidual_data hk.1).2.2.1 h.symm)
    (fun h => (edgeResidual_data hv.2).2.2.1 h.symm)
    ⟨hnot s hs.2 c hc.1,(edgeResidual_data hs.2).1,hks.ne.symm,hsv,
      hne.symm,he.1.2.1.ne,(hnot k hk.1 e he.1).symm,
      (hnot v hv.2 e he.1).symm,(hnot k hk.1 c hc.1).symm,
      (hnot v hv.2 c hc.1).symm,(edgeResidual_data hk.1).1.symm,
      (edgeResidual_data hv.2).1.symm⟩


omit [Fintype V] in
/-- The last interior vertex of a common connector lies in the support of its end `e`. -/
theorem CommonConnector.last_support {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (hG : EvenHoleFree G) :
    P.vertexAt (P.length-1) ∈ supportIn G (edgeResidual G x y) e := by
  have h := C.reverse.first_support hG
  rw [P.reverse_vertexAt (by have := C.three_le_length hG; omega)] at h
  exact h

omit [Fintype V] in
/-- The first contact of a common attachment on an exclusive connector
through the residual has even index, if the attachment misses the
exclusive end. Closing the prefix through the attachment and the shared
protector gives a hole of length three more than that index.

Manuscript proof: `lem:common-clique`.
-/
theorem common_first_contact_even {x y c a b : V}
    (hG : EvenHoleFree G) (P : InducedPath G a b)
    (ha : a ∈ edgeLeft G x y) (hc : c ∈ edgeCommon G x y) (hca : ¬ G.Adj c a)
    (hPM : P.interior ⊆ edgeResidual G x y)
    {i : ℕ} (hi0 : 0 < i) (hiL : i < P.length)
    (hci : G.Adj c (P.vertexAt i))
    (hmin : ∀ k < i, ¬ G.Adj c (P.vertexAt k)) : i % 2 = 0 := by
  have hiM := hPM (P.vertexAt_interior hi0 hiL)
  have hs : P.vertexAt i ∈ supportIn G (edgeResidual G x y) c := ⟨hci,hiM⟩
  by_cases h1 : i = 1
  · subst h1
    have hap := (P.vertexAt_adj_iff (i:=0) (j:=1) (Nat.zero_le _) hiL.le).2 (Or.inl rfl)
    rw [P.vertexAt_zero] at hap
    exact False.elim (hca (shared_protector_adj (squareFree_of_evenHoleFree hG) hiM
      (Or.inl rfl : x ∈ ({x,y} : Set V)) (fun he => ha.2.2 (he ▸ hc.2.2))
      hc.2.1 ha.2.1 hci hap))
  obtain ⟨Q,hQL,hQS⟩ := P.exists_reindexed_subpath_precise (i-1) id
    (by intro k hk; show k ≤ P.length; omega)
    (by intro k hk l hl h; exact h)
    (by intro k hk l hl; rfl)
    P.vertexAt_zero rfl
  have hodd := clean_contact_segment_odd hG ha hc hca hs Q (by omega)
    (by
      intro z hz
      obtain ⟨k,hk,he⟩ := hQS hz
      change P.vertexAt k=z at he
      subst he
      by_cases h0 : k=0
      · rw [h0,P.vertexAt_zero]
        exact Or.inl rfl
      · exact Or.inr ⟨hPM (P.vertexAt_interior (by omega) (by omega)),
          fun h => hmin k (by omega) h.1⟩)
    (by
      intro z hz
      obtain ⟨k,hk,he⟩ := hQS hz
      change P.vertexAt k=z at he
      subst he
      show G.Adj (P.vertexAt k) (P.vertexAt i) ↔ P.vertexAt k = P.vertexAt (i-1)
      rw [P.vertexAt_adj_iff (by omega) hiL.le]
      constructor
      · intro h
        exact congrArg P.vertexAt (by omega)
      · intro h
        have := P.vertexAt_inj (by omega) (by omega) h
        omega)
  omega

/-- For two nonadjacent common attachments, the first unoriented, every
vertex of the second support has a neighbour in the first support.
Otherwise choose an exclusive connector
clean relative to `e`. The even bridge `s,c,x,e,t` contradicts the
odd-ended contact intervals: on the whole interior if the connector
also misses `c`, and otherwise on the side of the unique (even) contact
of `c` containing the interval of `t`.

Manuscript proof: `lem:common-clique`.
-/
theorem EdgeCounterexampleData.neutral_common_nonedge_support_covers {x y c e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommonNeutral G x y) (he : e ∈ edgeCommon G x y)
    (hne : c ≠ e) (hno : ¬ G.Adj c e) :
    ∀ t ∈ supportIn G (edgeResidual G x y) e,
      ∃ s ∈ supportIn G (edgeResidual G x y) c, G.Adj s t := by
  classical
  intro t ht
  have hdis := common_nonedge_disjoint (squareFree_of_evenHoleFree hG) hc.1 he hne hno
  obtain ⟨m,hm,hem⟩ := D.properSupport e (edgeCommon_attachment he)
  obtain ⟨T,F,_⟩ := exists_support_component hm hem
  obtain ⟨a,ha,b,hb,hea,heb,P,hP⟩ := D.exists_clean_connector hG hsmall hbad he F
  let E : CleanExclusiveConnector (x:=x) (y:=y) (c:=e) G P :=
    ⟨ha,hb,he,hea,heb,hP.trans F.subset⟩
  have hPM : P.interior ⊆ edgeResidual G x y := fun _ h => (E.interior h).1
  have hrule : ∀ Q : InducedPath G a b, Q.interior ⊆ edgeResidual G x y →
      Q.length % 2 = 0 ∧ ∀ m ∈ edgeResidual G x y, m ∈ Q.support ∨ HasContact G m Q.support :=
    fun Q hQ => exclusive_connector_rule hG hHole D.edge hbad E.right a E.left Q hQ
  have hPL := (hrule P hPM).1
  have hca : ¬ G.Adj c a := fun h => hc.2.1 ⟨a,ha,h⟩
  have hcb : ¬ G.Adj c b := fun h => hc.2.2 ⟨b,hb,h⟩
  -- Odd-ended contact intervals on a connector clean relative to `f`.
  have interval {f v : V} (E' : CleanExclusiveConnector (x:=x) (y:=y) (c:=f) G P)
      (hv : v ∈ supportIn G (edgeResidual G x y) f) :
      ∃ i j, 0 < i ∧ i ≤ j ∧ j < P.length ∧ i%2=1 ∧ j%2=1 ∧
        ∀ k ≤ P.length, (P.closedContact v k ↔ i ≤ k ∧ k ≤ j) := by
    obtain ⟨i,j,hi,hij,hjL,hio,hjo,hvi,hvj,hbd⟩ :=
      E'.contact_extremes hG hHole D.edge hbad hv
    exact ⟨i,j,hi,hij,hjL,hio,hjo,E'.contact_interval_eq hG hrule hv.2
      (fun h => Set.disjoint_left.mp E'.disjoint_support h hv) hi hij hjL hvi hvj hbd⟩
  -- The even bridge s-c-x-e-t.
  have bridge {s t : V} (hs : s ∈ supportIn G (edgeResidual G x y) c)
      (ht : t ∈ supportIn G (edgeResidual G x y) e) (hst : ¬ G.Adj s t) :
      ∃ B : InducedPath G s t, B.length = 4 ∧
        ∀ z ∈ B.interior, z = c ∨ z = x ∨ z = e := by
    have hsx := edgeResidual_data hs.2
    have htx := edgeResidual_data ht.2
    have hcx : c ≠ x := fun h => hc.1.1 (Or.inl h)
    have hex : e ≠ x := fun h => he.1 (Or.inl h)
    have hse : ¬ G.Adj s e := fun h => Set.disjoint_left.mp hdis hs ⟨h.symm,hs.2⟩
    have hct : ¬ G.Adj t c := fun h => Set.disjoint_left.mp hdis ⟨h.symm,ht.2⟩ ht
    have hsc : s ≠ c := fun h =>
      attachment_outside_residual (edgeCommon_attachment hc.1) (h ▸ hs.2)
    have hse' : s ≠ e := fun h =>
      attachment_outside_residual (edgeCommon_attachment he) (h ▸ hs.2)
    have htc : t ≠ c := fun h =>
      attachment_outside_residual (edgeCommon_attachment hc.1) (h ▸ ht.2)
    have hte : t ≠ e := fun h =>
      attachment_outside_residual (edgeCommon_attachment he) (h ▸ ht.2)
    have hcx' := hc.1.2.1
    have hex' := he.2.1
    have hec : ¬ G.Adj e c := fun h => hno h.symm
    let w : ℕ → V := fun k => if k = 0 then c else if k = 1 then x else e
    obtain ⟨B,hBL,hBI⟩ := exists_path_of_indexed_interior (G:=G) (x:=s) (y:=t)
      (fun h => Set.disjoint_left.mp hdis hs (h ▸ ht)) hst w 2
      (by
        intro i hi j hj h
        interval_cases i <;> interval_cases j <;> simp_all [w])
      (by
        intro i hi j hj
        interval_cases i <;> interval_cases j <;>
          simp [w,hcx',hcx'.symm,hex',hex'.symm,hno,hec])
      (by
        intro i hi
        interval_cases i <;> simp [w,Ne.symm hsc,Ne.symm htc,Ne.symm hse',Ne.symm hte,
          Ne.symm hsx.1,Ne.symm htx.1])
      (by
        intro i hi
        interval_cases i <;> simp [w,hs.1.symm,hsx.2.2.1,hse])
      (by
        intro i hi
        interval_cases i <;> simp [w,hct,htx.2.2.1,ht.1.symm])
    refine ⟨B,hBL,?_⟩
    intro z hz
    rw [hBI] at hz
    obtain ⟨k,hk,rfl⟩ := hz
    interval_cases k <;> simp [w]
  -- The bridge contradicts two odd-ended intervals on a range missed by c.
  have finish {s t : V} (hs : s ∈ supportIn G (edgeResidual G x y) c)
      (ht : t ∈ supportIn G (edgeResidual G x y) e) (hst : ¬ G.Adj s t)
      {l r as bs at' bt : ℕ} (hl : 1 ≤ l) (hr : r < P.length)
      (hcl : ∀ k, l ≤ k → k ≤ r → ¬ G.Adj c (P.vertexAt k))
      (h1 : l ≤ as) (h2 : as ≤ bs) (h3 : bs ≤ r)
      (h4 : l ≤ at') (h5 : at' ≤ bt) (h6 : bt ≤ r)
      (hsI : ∀ k, l ≤ k → k ≤ r → (P.closedContact s k ↔ as ≤ k ∧ k ≤ bs))
      (htI : ∀ k, l ≤ k → k ≤ r → (P.closedContact t k ↔ at' ≤ k ∧ k ≤ bt))
      (o1 : as % 2 = 1) (o2 : bs % 2 = 1) (o3 : at' % 2 = 1) (o4 : bt % 2 = 1) :
      False := by
    obtain ⟨B,hBL,hBI⟩ := bridge hs ht hst
    have hclean : BridgeCleanOn P B l r := by
      intro k hk hk'
      have hkM := E.interior (P.vertexAt_interior (i:=k) (by omega) (by omega))
      refine ⟨fun hz => ?_,fun _ _ z hz => ?_⟩
      · rcases hBI _ hz with h|h|h
        · exact attachment_outside_residual (edgeCommon_attachment hc.1) (h ▸ hkM.1)
        · exact (edgeResidual_data hkM.1).1 h
        · exact attachment_outside_residual (edgeCommon_attachment he) (h ▸ hkM.1)
      · intro h
        rcases hBI z hz with h'|h'|h' <;> rw [h'] at h
        · exact hcl k hk hk' h
        · exact (edgeResidual_data hkM.1).2.2.1 h.symm
        · exact hkM.2 ⟨h,hkM.1⟩
    have hgeom := P.even_bridge_interval_geometry B hG (by omega) (by omega) hclean
      h1 h2 h3 h4 h5 h6 (by omega) hsI htI
    omega
  have htP : t ∉ P.support := fun h => Set.disjoint_left.mp E.disjoint_support h ht
  by_contra hn
  have hmiss {s : V} (hs : s ∈ supportIn G (edgeResidual G x y) c) : ¬ G.Adj s t :=
    fun h => hn ⟨s,hs,h⟩
  obtain ⟨it,jt,hit,hijt,hjtL,hito,hjto,htI⟩ := interval E ht
  by_cases hcP : HasContact G c P.support
  · -- The unique contact of c is at an even index i.
    obtain ⟨i,j,hi0,hij,hjL,hci,hcj,hbd⟩ := P.interior_contact_extremes hcP hca hcb
    have hie := common_first_contact_even hG P ha hc.1 hca hPM hi0 (by omega) hci
      (fun k hk h => by have := (hbd k (by omega) h).1; omega)
    have hRL : P.reverse.length = P.length := rfl
    have hc' : c ∈ edgeCommon G y x := edgeCommon_symm (G:=G) x y ▸ hc.1
    have hPM' : P.reverse.interior ⊆ edgeResidual G y x := by
      rw [P.reverse_interior,← edgeResidual_symm (G:=G) x y]
      exact hPM
    have hje := common_first_contact_even hG P.reverse hb hc' hcb hPM'
      (i:=P.length-j) (by omega) (by omega)
      (by
        rw [P.reverse_vertexAt (by omega),show P.length-(P.length-j)=j by omega]
        exact hcj)
      (by
        intro k hk h
        rw [P.reverse_vertexAt (by omega)] at h
        have := (hbd _ (by omega) h).2
        omega)
    have hsi : P.vertexAt i ∈ supportIn G (edgeResidual G x y) c :=
      ⟨hci,hPM (P.vertexAt_interior hi0 (by omega))⟩
    have hji : j = i := by
      by_contra hji
      have hsj : P.vertexAt j ∈ supportIn G (edgeResidual G x y) c :=
        ⟨hcj,hPM (P.vertexAt_interior (by omega) hjL)⟩
      have hne' : P.vertexAt i ≠ P.vertexAt j := fun h =>
        hji (P.vertexAt_inj (by omega) (by omega) h).symm
      have hadj := D.common_support_clique hG hsmall hHole hbad hc.1 hsi hsj hne'
      have := (P.vertexAt_adj_iff (by omega) (by omega)).1 hadj
      omega
    have hcon (k : ℕ) (hk : k ≤ P.length) (h : G.Adj c (P.vertexAt k)) : k = i := by
      have := hbd k hk h
      omega
    have hsc (k : ℕ) (hk : k ≤ P.length) :
        P.closedContact (P.vertexAt i) k ↔ (k = i ∨ k+1 = i ∨ i+1 = k) := by
      unfold InducedPath.closedContact
      rw [P.vertexAt_adj_iff (by omega) hk]
      constructor
      · rintro (h|h)
        · exact Or.inl (P.vertexAt_inj hk (by omega) h)
        · omega
      · rintro (h|h|h)
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    have hti : ¬ (it ≤ i ∧ i ≤ jt) := by
      intro h
      rcases (htI i (by omega)).2 h with h'|h'
      · exact htP (h' ▸ P.vertexAt_mem_support i)
      · exact hmiss hsi h'.symm
    rcases (by omega : jt < i ∨ i < it) with hlt|hlt
    · exact finish hsi ht (hmiss hsi) (l:=1) (r:=i-1) (as:=i-1) (bs:=i-1)
        (at':=it) (bt:=jt) le_rfl (by omega)
        (fun k _ hk h => by have := hcon k (by omega) h; omega)
        (by omega) le_rfl le_rfl (by omega) hijt (by omega)
        (fun k _ hk => by rw [hsc k (by omega)]; constructor <;> intro h <;> omega)
        (fun k _ _ => htI k (by omega))
        (by omega) (by omega) hito hjto
    · exact finish hsi ht (hmiss hsi) (l:=i+1) (r:=P.length-1) (as:=i+1) (bs:=i+1)
        (at':=it) (bt:=jt) (by omega) (by omega)
        (fun k hk _ h => by have := hcon k (by omega) h; omega)
        le_rfl le_rfl (by omega) (by omega) hijt (by omega)
        (fun k hk _ => by rw [hsc k (by omega)]; constructor <;> intro h <;> omega)
        (fun k _ _ => htI k (by omega))
        (by omega) (by omega) hito hjto
  · -- The connector is clean relative to c as well.
    obtain ⟨s,hsM,hcs⟩ := D.effective c (edgeCommon_attachment hc.1)
    have hs : s ∈ supportIn G (edgeResidual G x y) c := ⟨hcs,hsM⟩
    let E' : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P :=
      ⟨ha,hb,hc.1,hca,hcb,fun z hz =>
        ⟨hPM hz,fun h => hcP ⟨z,P.splice_interior_subset_support hz,h.1⟩⟩⟩
    obtain ⟨is,js,his,hijs,hjsL,hiso,hjso,hsI⟩ := interval E' hs
    exact finish hs ht (hmiss hs) (l:=1) (r:=P.length-1) (as:=is) (bs:=js)
      (at':=it) (bt:=jt) le_rfl (by omega)
      (fun k _ _ h => hcP ⟨_,P.vertexAt_mem_support k,h⟩)
      (by omega) hijs (by omega) (by omega) hijt (by omega)
      (fun k _ _ => hsI k (by omega)) (fun k _ _ => htI k (by omega))
      hiso hjso hito hjto

/-- The existential support-edge consequence used in the length-three
argument. The stronger pointwise covering statement is above.

Manuscript proof: `lem:common-clique`.
-/
theorem EdgeCounterexampleData.neutral_common_nonedge_support_adj {x y c e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommonNeutral G x y) (he : e ∈ edgeCommon G x y)
    (hne : c ≠ e) (hno : ¬ G.Adj c e) :
    ∃ s ∈ supportIn G (edgeResidual G x y) c,
      ∃ t ∈ supportIn G (edgeResidual G x y) e, G.Adj s t := by
  obtain ⟨t,htM,het⟩ := D.effective e (edgeCommon_attachment he)
  have ht : t ∈ supportIn G (edgeResidual G x y) e := ⟨het,htM⟩
  obtain ⟨s,hs,hst⟩ := D.neutral_common_nonedge_support_covers hG hsmall hHole hbad
    hc he hne hno t ht
  exact ⟨s,hs,t,ht,hst⟩

/-- The length-three theorem for a shortest common connector:
the neutral ends have adjacent support vertices, giving a connector
of length three.

Manuscript proof: `lem:common-clique`.
-/
theorem CommonConnector.shortest_length_three {x y c e : V}
    {P : InducedPath G c e} (C : CommonConnector G P x y)
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hshort : ∀ Q : InducedPath G c e, Q.interior ⊆ edgeResidual G x y → P.length ≤ Q.length) :
    P.length=3 := by
  have hp := C.three_le_length hG
  have hc := C.start_neutral D hG hsmall hHole hA hB hbad
  obtain ⟨s,hs,t,ht,hst⟩ := D.neutral_common_nonedge_support_adj hG hsmall hHole hbad
    hc C.commonE C.distinct C.nonedge
  have hdis := common_nonedge_disjoint (squareFree_of_evenHoleFree hG)
    C.commonC C.commonE C.distinct C.nonedge
  obtain ⟨Q,hQL,hQI⟩ := exists_three_edge_path hs.1 hst ht.1.symm C.distinct
    (fun h => Set.disjoint_left.mp hdis ⟨h,ht.2⟩ ht)
    (fun h => Set.disjoint_left.mp hdis hs ⟨h.symm,hs.2⟩) C.nonedge
  have := hshort Q (by
    rw [hQI]
    rintro z (rfl|rfl)
    · exact hs.2
    · exact ht.2)
  omega

/-- Choose the adjacent pair at the ends of the shortest connector.
Unlike the former bridge argument, no prescribed support vertex
has to be extended to a pair.

Manuscript proof: `lem:common-clique`.
-/
theorem EdgeCounterexampleData.exists_shortest_neutral_pair {x y c e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommon G x y) (he : e ∈ edgeCommon G x y)
    (hne : c ≠ e) (hno : ¬ G.Adj c e) :
    ∃ s t, NeutralSupportPair G x y c e s t ∧
      (∀ v ∈ edgeResidual G x y, v=s ∨ v=t ∨ G.Adj v s ∨ G.Adj v t) := by
  classical
  obtain ⟨P,C,hshort⟩ := D.exists_shortest_common_connector hc he hne hno
  have hlen := C.shortest_length_three D hG hsmall hHole hA hB hbad hshort
  have hc₀ := C.start_neutral D hG hsmall hHole hA hB hbad
  have he₀ := C.reverse.start_neutral D hG hsmall hHole hA hB hbad
  have hs := C.first_support hG
  have ht := C.last_support hG
  rw [hlen] at ht
  change P.vertexAt 2 ∈ supportIn G (edgeResidual G x y) e at ht
  have hst := (P.vertexAt_adj_iff (i:=1) (j:=2) (by omega) (by omega)).2 (Or.inl rfl)
  have hdis := common_nonedge_disjoint (squareFree_of_evenHoleFree hG) hc he hne hno
  refine ⟨P.vertexAt 1,P.vertexAt 2,⟨hc₀,he₀,hne,hno,hs,ht,hst,
    fun h => Set.disjoint_left.mp hdis ⟨h,ht.2⟩ ht,
    fun h => Set.disjoint_left.mp hdis hs ⟨h,hs.2⟩⟩,?_⟩
  -- A length-three dominating connector has a dominating interior:
  -- common-support cliqueness rules out contacts only at its ends.
  have hlast : P.vertexAt 3 = e := by
    rw [← hlen]
    exact P.vertexAt_last
  have hpath (z : V) (hz : z ∈ P.support) :
      z=c ∨ z=P.vertexAt 1 ∨ z=P.vertexAt 2 ∨ z=e := by
    obtain ⟨i,hi,hiz⟩ := P.mem_support_iff_index.mp hz
    have hi' : i ≤ 3 := by omega
    interval_cases i
    · exact Or.inl (hiz.symm.trans P.vertexAt_zero)
    · exact Or.inr (Or.inl hiz.symm)
    · exact Or.inr (Or.inr (Or.inl hiz.symm))
    · exact Or.inr (Or.inr (Or.inr (hiz.symm.trans hlast)))
  intro v hv
  by_contra hn
  have hvs : v ≠ P.vertexAt 1 := fun h => hn (Or.inl h)
  have hvt : v ≠ P.vertexAt 2 := fun h => hn (Or.inr (Or.inl h))
  have hnvs : ¬ G.Adj v (P.vertexAt 1) := fun h => hn (Or.inr (Or.inr (Or.inl h)))
  have hnvt : ¬ G.Adj v (P.vertexAt 2) := fun h => hn (Or.inr (Or.inr (Or.inr h)))
  have hvc : ¬ G.Adj v c := fun h =>
    hnvs (D.common_support_clique hG hsmall hHole hbad hc ⟨h.symm,hv⟩ hs hvs)
  have hve : ¬ G.Adj v e := fun h =>
    hnvt (D.common_support_clique hG hsmall hHole hbad he ⟨h.symm,hv⟩ ht hvt)
  rcases C.dominates_residual D hG hsmall hHole hA hB hbad v hv with h|⟨z,hz,hvz⟩
  · rcases hpath v h with h|h|h|h
    · exact attachment_outside_residual (edgeCommon_attachment hc) (h ▸ hv)
    · exact hvs h
    · exact hvt h
    · exact attachment_outside_residual (edgeCommon_attachment he) (h ▸ hv)
  · rcases hpath z hz with rfl|rfl|rfl|rfl
    · exact hvc hvz
    · exact hnvs hvz
    · exact hnvt hvz
    · exact hve hvz

end EvenHoleFreeGraphs
