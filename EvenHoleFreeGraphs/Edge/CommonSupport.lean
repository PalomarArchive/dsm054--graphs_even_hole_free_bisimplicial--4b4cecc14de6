module

public import EvenHoleFreeGraphs.Edge.CommonContactIntervals
public import EvenHoleFreeGraphs.Connectors.BridgeTrace
public import EvenHoleFreeGraphs.Connectors.IntervalBridge

/-! Common supports are cliques, and any two of their vertices share
a contact on every clean connector. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Contact set of an external vertex v on a clean exclusive connector is
the full index interval between its extreme contacts i and j.
Convexity (B1) supplies the interior; the extremes supply the bounds.

Manuscript statement: `lem:common-intervals`.
-/
theorem CleanExclusiveConnector.contact_interval_eq {x y c a b v : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (hG : EvenHoleFree G)
    (hrule : ∀ Q : InducedPath G a b, Q.interior ⊆ edgeResidual G x y →
      Q.length % 2 = 0 ∧ ∀ m ∈ edgeResidual G x y, m ∈ Q.support ∨ HasContact G m Q.support)
    (hv : v ∈ edgeResidual G x y) (hvP : v ∉ P.support)
    {i j : ℕ} (_hi : 0 < i) (hij : i ≤ j) (hj : j < P.length)
    (hadjI : G.Adj v (P.vertexAt i)) (hadjJ : G.Adj v (P.vertexAt j))
    (hbounds : ∀ k ≤ P.length, G.Adj v (P.vertexAt k) → i ≤ k ∧ k ≤ j) :
    ∀ k ≤ P.length, (P.closedContact v k ↔ i ≤ k ∧ k ≤ j) := by
  have hPM : P.interior ⊆ edgeResidual G x y := fun _ h => (E.interior h).1
  obtain ⟨i', j', _, hj'L, hiff⟩ := closedContact_interval (squareFree_of_evenHoleFree hG) hrule P hPM hv
  intro k hk
  constructor
  · intro hc
    rcases hc with he | ha
    · exact absurd (by rw [← he]; exact P.vertexAt_mem_support k) hvP
    · exact hbounds k hk ha
  · rintro ⟨h1, h2⟩
    obtain ⟨hI1, hI2⟩ := (hiff i (by omega)).1 (Or.inr hadjI)
    obtain ⟨hJ1, hJ2⟩ := (hiff j (by omega)).1 (Or.inr hadjJ)
    exact (hiff k hk).2 ⟨by omega, by omega⟩

/-- Nonadjacent common-support vertices give an even bridge with two
odd-ended interval contact sets (plan B2 route). -/
theorem CleanExclusiveConnector.ordered_contacts_adj {x y c a b s t : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hs : s ∈ supportIn G (edgeResidual G x y) c)
    (ht : t ∈ supportIn G (edgeResidual G x y) c)
    (hne : s≠t) :
    G.Adj s t := by
  classical
  by_contra hno
  obtain ⟨B,hBL,hBI⟩ := exists_two_edge_path hs.1.symm ht.1 hne hno
  have hrule : ∀ Q : InducedPath G a b, Q.interior ⊆ edgeResidual G x y →
      Q.length % 2 = 0 ∧ ∀ m ∈ edgeResidual G x y, m ∈ Q.support ∨ HasContact G m Q.support :=
    fun Q hQ => exclusive_connector_rule hG hHole hxy hbad E.right a E.left Q hQ
  have hsout : s ∉ P.support := fun h =>
    Set.disjoint_left.mp E.disjoint_support h hs
  have htout : t ∉ P.support := fun h =>
    Set.disjoint_left.mp E.disjoint_support h ht
  obtain ⟨is,js,his,hijs,hjsL,hiso,hjso,hsi,hsj,hbs⟩ :=
    E.contact_extremes hG hHole hxy hbad hs
  obtain ⟨it,jt,hit,hijt,hjtL,hito,hjto,hti,htj,hbt⟩ :=
    E.contact_extremes hG hHole hxy hbad ht
  have hcs := E.contact_interval_eq hG hrule hs.2 hsout his hijs hjsL hsi hsj hbs
  have hct := E.contact_interval_eq hG hrule ht.2 htout hit hijt hjtL hti htj hbt
  have hclean : BridgeCleanOn P B 1 (P.length-1) := by
    intro i hi hiL
    have hm := E.interior (P.vertexAt_interior (i:=i) (by omega) (by omega))
    constructor
    · intro h
      rw [hBI] at h
      have he : P.vertexAt i=c := h
      exact attachment_outside_residual (edgeCommon_attachment E.common) (he ▸ hm.1)
    · intro _ _ z hz hadj
      rw [hBI] at hz
      have he : z=c := hz
      exact hm.2 ⟨he ▸ hadj,hm.1⟩
  have hgeom := P.even_bridge_interval_geometry B hG (by omega) (by omega) hclean
    (l := 1) (r := P.length-1) (as := is) (bs := js) (at' := it) (bt := jt)
    (by omega) hijs (by omega) (by omega) hijt (by omega) (by omega)
    (fun k hk1 hk2 => hcs k (by omega))
    (fun k hk1 hk2 => hct k (by omega))
  omega

/-- Manuscript statement: `lem:common-intervals`.
-/
theorem EdgeCounterexampleData.common_support_clique {x y c : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommon G x y) :
    G.IsClique (supportIn G (edgeResidual G x y) c) := by
  obtain ⟨m,hm,hcm⟩ := D.properSupport c (edgeCommon_attachment hc)
  obtain ⟨T,E,_⟩ := exists_support_component hm hcm
  obtain ⟨a,ha,b,hb,hca,hcb,P,hP⟩ := D.exists_clean_connector hG hsmall hbad hc E
  let C : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P :=
    ⟨ha,hb,hc,hca,hcb,hP.trans E.subset⟩
  intro s hs t ht hne
  exact C.ordered_contacts_adj hG hHole D.edge hbad hs ht hne

omit [Fintype V] in
/-- Two adjacent external vertices are an induced path with
explicit support. -/
theorem exists_adjacent_path {s t : V} (hst : G.Adj s t) :
    ∃ B : InducedPath G s t, B.length=1 ∧ B.support=({s,t} : Set V) := by
  classical
  let w (i : ℕ) := if i=0 then s else t
  obtain ⟨B,hBL,hidx⟩ := exists_indexed_path_exact (G:=G) (x:=s) (y:=t) 1 w
    (by simp [w]) (by simp [w])
    (by
      intro i hi j hj he
      interval_cases i <;> interval_cases j <;> simp_all [w,hst.ne])
    (by
      intro i hi j hj
      interval_cases i <;> interval_cases j <;> simp [w,hst,hst.symm])
  refine ⟨B,hBL,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,he⟩ := B.mem_support_iff_index.mp hz
    rw [hidx i (by omega)] at he
    have h : i ≤ 1 := by omega
    interval_cases i
    · exact Or.inl (by simpa [w] using he.symm)
    · exact Or.inr (by simpa [w] using he.symm)
  · rintro (he|he)
    · exact B.mem_support_iff_index.mpr ⟨0,Nat.zero_le _,B.vertexAt_zero.trans he.symm⟩
    · exact B.mem_support_iff_index.mpr ⟨B.length,le_rfl,B.vertexAt_last.trans he.symm⟩

/-- Outer-contact contradiction. Two common-support vertices
u, v joined by an edge, with opposite private outer contacts, have contact
extremes i (of u) and j (of v) such that all contacts of u and v lie in
[i, j]. Splicing the edge uv into the prefix up to i and the suffix from
j gives an induced connector of the opposite parity. Contradiction. -/
theorem CleanExclusiveConnector.ordered_outer_false {x y c a b : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    {u v : V} {i j : ℕ}
    (hu : u ∈ supportIn G (edgeResidual G x y) c)
    (hv : v ∈ supportIn G (edgeResidual G x y) c)
    (huv : G.Adj u v)
    (hvi : ¬ G.Adj v (P.vertexAt i))
    (huj : ¬ G.Adj u (P.vertexAt j))
    (hio : i % 2 = 1) (hjo : j % 2 = 1)
    (_hi0 : 0 < i) (hjL : j < P.length)
    (hui : G.Adj u (P.vertexAt i)) (hvj : G.Adj v (P.vertexAt j))
    (boundU : ∀ k ≤ P.length, G.Adj u (P.vertexAt k) → i ≤ k ∧ k ≤ j)
    (boundV : ∀ k ≤ P.length, G.Adj v (P.vertexAt k) → i ≤ k ∧ k ≤ j) : False := by
  classical
  have hPM : P.interior ⊆ edgeResidual G x y := fun _ h => (E.interior h).1
  have hPL := (exclusive_connector_rule hG hHole hxy hbad E.right a E.left P hPM).1
  have hij := (boundV j (by omega) hvj).1
  have hneij : i≠j := by
    intro h
    exact hvi (by rw [h]; exact hvj)
  obtain ⟨A,hAL,hAS⟩ := exists_adjacent_path huv
  have hd : Disjoint P.support A.support := by
    rw [hAS]
    exact E.disjoint_support.mono_right (by
      rintro z (he|he)
      · exact he.symm ▸ hu
      · exact he.symm ▸ hv)
  obtain ⟨Q,hQL,hQS⟩ := P.splice_external_interval A (i:=i) (j:=j)
    (by omega) (by omega) hd
    (by
      intro z hz w hw
      rw [hAS] at hw
      obtain ⟨k,_,hk,rfl⟩ := hz
      rcases hw with he|he
      · subst w
        constructor
        · intro h
          have hb := boundU k (by omega) h.symm
          exact ⟨congrArg P.vertexAt (by omega : k=i),rfl⟩
        · rintro ⟨h,_⟩
          rw [h]
          exact hui.symm
      · subst w
        constructor
        · intro h
          have hb := boundV k (by omega) h.symm
          have he : k=i := by omega
          exact False.elim (hvi (he ▸ h.symm))
        · rintro ⟨_,h⟩
          exact False.elim (huv.ne h.symm))
    (by
      intro w hw z hz
      rw [hAS] at hw
      obtain ⟨k,hk,hkL,rfl⟩ := hz
      rcases hw with he|he
      · subst w
        constructor
        · intro h
          have hb := boundU k hkL h
          have he : k=j := by omega
          exact False.elim (huj (he ▸ h))
        · rintro ⟨h,_⟩
          exact False.elim (huv.ne h)
      · subst w
        constructor
        · intro h
          have hb := boundV k hkL h
          exact ⟨rfl,congrArg P.vertexAt (by omega : k=j)⟩
        · rintro ⟨_,h⟩
          rw [h]
          exact hvj)
  have hQM : Q.interior ⊆ edgeResidual G x y := by
    intro z hz
    rcases hQS (Q.splice_interior_subset_support hz) with (h|h)|h
    · obtain ⟨k,_,hk,he⟩ := h
      have hk0 : 0 < k := by
        by_contra hn
        have e : k=0 := by omega
        rw [e,P.vertexAt_zero] at he
        exact Q.interior_ne_left hz he.symm
      exact he ▸ hPM (P.vertexAt_interior hk0 (by omega))
    · rw [hAS] at h
      exact h.elim (fun he => he.symm ▸ hu.2) (fun he => he.symm ▸ hv.2)
    · obtain ⟨k,hk,hkL,he⟩ := h
      have hk' : k < P.length := by
        by_contra hn
        have e : k=P.length := by omega
        rw [e,P.vertexAt_last] at he
        exact Q.interior_ne_right hz he.symm
      exact he ▸ hPM (P.vertexAt_interior (by omega) hk')
  have hq := (exclusive_connector_rule hG hHole hxy hbad E.right a E.left Q hQM).1
  omega

/-- Common-support vertices share a contact on every clean exclusive
connector. It suffices to exclude disjoint contact intervals: their
outer ends are odd, and splicing through the edge between the support
vertices changes parity. Full nesting is not needed.

Manuscript statement: `lem:common-intervals`.
-/
theorem CleanExclusiveConnector.shared_contact {x y c a b s t : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hs : s ∈ supportIn G (edgeResidual G x y) c)
    (ht : t ∈ supportIn G (edgeResidual G x y) c) :
    ∃ z ∈ P.support, G.Adj s z ∧ G.Adj t z := by
  classical
  have adjOf {v : V} (hv : v ∈ supportIn G (edgeResidual G x y) c)
      {k : ℕ} (hc : P.closedContact v k) : G.Adj v (P.vertexAt k) :=
    hc.resolve_left (fun he => Set.disjoint_left.mp E.disjoint_support
      (he ▸ P.vertexAt_mem_support k) hv)
  have hrule : ∀ Q : InducedPath G a b, Q.interior ⊆ edgeResidual G x y →
      Q.length % 2 = 0 ∧ ∀ m ∈ edgeResidual G x y, m ∈ Q.support ∨ HasContact G m Q.support :=
    fun Q hQ => exclusive_connector_rule hG hHole hxy hbad E.right a E.left Q hQ
  obtain ⟨is,js,his,hijs,hjsL,hiso,hjso,hsi,hsj,hbs⟩ :=
    E.contact_extremes hG hHole hxy hbad hs
  obtain ⟨it,jt,hit,hijt,hjtL,hito,hjto,hti,htj,hbt⟩ :=
    E.contact_extremes hG hHole hxy hbad ht
  have hcs := E.contact_interval_eq hG hrule hs.2
    (fun h => Set.disjoint_left.mp E.disjoint_support h hs) his hijs hjsL hsi hsj hbs
  have hct := E.contact_interval_eq hG hrule ht.2
    (fun h => Set.disjoint_left.mp E.disjoint_support h ht) hit hijt hjtL hti htj hbt
  by_contra hn
  have hne : s ≠ t := fun he => hn ⟨P.vertexAt is,P.vertexAt_mem_support is,hsi,he ▸ hsi⟩
  have hst := E.ordered_contacts_adj hG hHole hxy hbad hs ht hne
  have separate {u v : V} (hu : u ∈ supportIn G (edgeResidual G x y) c)
      (hv : v ∈ supportIn G (edgeResidual G x y) c) (huv : G.Adj u v)
      {i j k l : ℕ} (hi : 0 < i) (hij : i ≤ j) (hkl : k ≤ l) (hl : l < P.length)
      (hio : i % 2 = 1) (hlo : l % 2 = 1)
      (hui : G.Adj u (P.vertexAt i)) (hvl : G.Adj v (P.vertexAt l))
      (hU : ∀ r ≤ P.length, P.closedContact u r ↔ i ≤ r ∧ r ≤ j)
      (hV : ∀ r ≤ P.length, P.closedContact v r ↔ k ≤ r ∧ r ≤ l)
      (hsep : j < k) : False := by
    have hvi' : ¬ G.Adj v (P.vertexAt i) := fun ha => by
      have := (hV i (by omega)).1 (Or.inr ha)
      omega
    have huj' : ¬ G.Adj u (P.vertexAt l) := fun ha => by
      have := (hU l (by omega)).1 (Or.inr ha)
      omega
    have hbU (r : ℕ) (hr : r ≤ P.length) (had : G.Adj u (P.vertexAt r)) :
        i ≤ r ∧ r ≤ l := by
      have := (hU r hr).1 (Or.inr had)
      omega
    have hbV (r : ℕ) (hr : r ≤ P.length) (had : G.Adj v (P.vertexAt r)) :
        i ≤ r ∧ r ≤ l := by
      have := (hV r hr).1 (Or.inr had)
      omega
    exact E.ordered_outer_false hG hHole hxy hbad hu hv huv hvi' huj'
      hio hlo hi hl hui hvl hbU hbV
  by_cases h : is ≤ it
  · have hsep : js < it := by
      by_contra h'
      exact hn ⟨P.vertexAt it,P.vertexAt_mem_support it,
        adjOf hs ((hcs it (by omega)).2 ⟨h,by omega⟩),hti⟩
    exact separate hs ht hst his hijs hijt hjtL hiso hjto hsi htj hcs hct hsep
  · have hsep : jt < is := by
      by_contra h'
      exact hn ⟨P.vertexAt is,P.vertexAt_mem_support is,hsi,
        adjOf ht ((hct is (by omega)).2 ⟨by omega,by omega⟩)⟩
    exact separate ht hs hst.symm hit hijt hijs hjsL hito hjso hti hsj hct hcs hsep

end EvenHoleFreeGraphs
