module

public import EvenHoleFreeGraphs.Connectors.GateIncidence

/-! Gate activation. Shortestness clears the tail; domination and parity
force all support vertices to see its gate. The gate may be the reference
endpoint. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Gate completeness. If a support vertex `w` of `c` sees the gate `P.vertexAt 2`,
then every vertex `z` of the support of a nonadjacent `e` sees it too. Otherwise a
rerouted connector to `d` has parity opposite to `P`, contradicting the parity rule.

Manuscript statement: `lem:gate`.
-/
theorem FixedTailContext.opposite_gate_complete {A M : Set V}
    {a d h c e w z : V} {ε : ℕ} (H : FixedTailContext G A M d h ε)
    (hG : SquareFree G) (ha : a ∈ A) (hc : c ∈ A) (he : e ∈ A)
    (hce : c ≠ e) (hno : ¬ G.Adj c e)
    (P : InducedPath G a d) (hL : 2 ≤ P.length) (hPM : P.interior ⊆ M)
    (hclear : ∀ i, 2 ≤ i → i ≤ P.length → ∀ c ∈ A,
      P.vertexAt i ∉ supportIn G M c)
    (hfar : ∀ i, 3 ≤ i → i ≤ P.length → ∀ c ∈ A,
      ∀ w ∈ supportIn G M c, ¬ G.Adj w (P.vertexAt i))
    (hw : w ∈ supportIn G M c) (hz : z ∈ supportIn G M e)
    (hwg : G.Adj w (P.vertexAt 2)) :
    G.Adj z (P.vertexAt 2) := by
  classical
  by_contra hzg
  let T := P.interval 2 P.length
  have hT : CutConnected G T := P.interval_connected hL le_rfl
  have htM (i : ℕ) (hi : 2 ≤ i) (hil : i < P.length) :
      P.vertexAt i ∈ M := hPM (P.vertexAt_interior (by omega) hil)
  have htMiss (v : V) (hv : v ∈ T) : ¬ G.Adj e v := by
    obtain ⟨i,hi,hil,rfl⟩ := hv
    intro had
    by_cases hl : i=P.length
    · rw [hl,P.vertexAt_last] at had
      exact H.refMisses e he had
    · exact hclear i hi hil e he ⟨had,htM i hi (by omega)⟩
  have htOutside (v : V) (hv : v ∈ T) : v ≠ e := by
    obtain ⟨i,hi,hil,rfl⟩ := hv
    intro eq
    by_cases hl : i=P.length
    · rw [hl,P.vertexAt_last] at eq
      exact H.refDistinct e he eq.symm
    · exact H.outside e he (eq ▸ htM i hi (by omega))
  have hwT : w ∉ T := by
    rintro ⟨i,hi,hil,eq⟩
    exact hclear i hi hil c hc (eq.symm ▸ hw)
  have hzT : z ∉ T := by
    rintro ⟨i,hi,hil,eq⟩
    exact hclear i hi hil e he (eq.symm ▸ hz)
  have hzMiss (v : V) (hv : v ∈ T) : ¬ G.Adj z v := by
    obtain ⟨i,hi,hil,rfl⟩ := hv
    by_cases h2 : i=2
    · simpa only [h2] using hzg
    · exact hfar i (by omega) hil e he z hz
  have hd := H.nonedge_support_disjoint hG hc he hce hno
  have hzwne : z ≠ w := fun eq => Set.disjoint_left.mp hd hw (eq ▸ hz)
  have hzc : ¬ G.Adj z c := fun had =>
    Set.disjoint_left.mp hd ⟨had.symm,hz.2⟩ hz
  have hew : ¬ G.Adj e w := fun had =>
    Set.disjoint_left.mp hd hw ⟨had,hw.2⟩
  -- Any connector in the region c,w,T supplies domination.
  let W := insert c (insert w T)
  have hW : CutConnected G W :=
    (hT.insert_contact (show HasContact G w T from
      ⟨P.vertexAt 2,⟨2,le_rfl,hL,rfl⟩,hwg⟩)).insert_contact
      ⟨w,Or.inl rfl,hw.1⟩
  have hdW : d ∈ W := Or.inr (Or.inr ⟨P.length,hL,le_rfl,P.vertexAt_last⟩)
  obtain ⟨R,hRW⟩ := exists_inducedPath_in_cutConnected hW
    (show c ∈ W from Or.inl rfl) hdW
  have hRM : R.interior ⊆ M := by
    intro v hv
    have hs : v ∈ R.support := by
      obtain ⟨i,_,_,eq⟩ := hv
      exact ⟨i,eq⟩
    rcases hRW hs with eq|(eq|ht)
    · exact False.elim (R.interior_ne_left hv eq)
    · exact eq.symm ▸ hw.2
    · obtain ⟨i,hi,hil,eq⟩ := ht
      have hlt : i < P.length := by
        by_contra hn
        have hl : i=P.length := by omega
        rw [hl,P.vertexAt_last] at eq
        exact R.interior_ne_right hv eq.symm
      exact eq ▸ htM i hi hlt
  have hzW : z ∉ W := by
    rintro (eq|(eq|ht))
    · exact H.outside c hc (eq ▸ hz.2)
    · exact hzwne eq
    · exact hzT ht
  have hzw : G.Adj z w := by
    rcases (H.rule c hc R hRM).2 z hz.2 with hs|⟨v,hv,hzv⟩
    · exact False.elim (hzW (hRW hs))
    · rcases hRW hv with eq|(eq|ht)
      · exact False.elim (hzc (eq ▸ hzv))
      · exact eq ▸ hzv
      · exact False.elim (hzMiss v ht hzv)
  -- Now the prefix e,z,w followed by T has the wrong parity.
  -- attach_last_contact also allows index two to be the last
  -- vertex, so this covers length two without a separate case.
  obtain ⟨B,hBL,hBidx⟩ := P.attach_last_contact hL
    (fun i hi hil eq => hwT ⟨i,hi,hil,eq.symm⟩) hwg
    (fun i hi hil => hfar i (by omega) hil c hc w hw)
  have hBS : B.support ⊆ insert w T := by
    intro v hv
    obtain ⟨i,hi,eq⟩ := B.mem_support_iff_index.mp hv
    by_cases h0 : i=0
    · rw [h0,B.vertexAt_zero] at eq
      exact Or.inl eq.symm
    · rw [hBidx i (by omega) hi] at eq
      exact Or.inr ⟨2+i-1,by omega,by omega,eq⟩
  have hBM : B.interior ⊆ M := by
    intro v hv
    obtain ⟨i,hi,hil,eq⟩ := B.exists_interior_offset hv
    rw [hBidx i hi hil.le] at eq
    exact eq ▸ htM (2+i-1) (by omega) (by omega)
  have hzB : z ∉ B.support := by
    intro hv
    rcases hBS hv with eq|ht
    · exact hzwne eq
    · exact hzT ht
  obtain ⟨C,hCL,hCI,hCS⟩ := B.prepend_with_regions (by omega) hzB hzw
    (by
      intro v hv hvw
      rcases hBS hv with eq|ht
      · exact False.elim (hvw eq)
      · exact hzMiss v ht) hBM
  have hCM : C.interior ⊆ M := by
    intro v hv
    rcases hCI hv with eq|hm
    · exact eq.symm ▸ hw.2
    · exact hm
  have heC : e ∉ C.support := by
    intro hv
    rcases hCS hv with eq|hs
    · exact hz.1.ne eq
    · rcases hBS hs with eq|ht
      · exact H.outside e he (eq.symm ▸ hw.2)
      · exact htOutside e ht rfl
  obtain ⟨Q,hQL,hQI,_⟩ := C.prepend_with_regions (by omega) heC hz.1
    (by
      intro v hv hvz
      rcases hCS hv with eq|hs
      · exact False.elim (hvz eq)
      · rcases hBS hs with eq|ht
        · exact eq.symm ▸ hew
        · exact htMiss v ht) hCM
  have hQM : Q.interior ⊆ M := by
    intro v hv
    rcases hQI hv with eq|hm
    · exact eq.symm ▸ hz.2
    · exact hm
  have hp := (H.rule a ha P hPM).1
  have hq := (H.rule e he Q hQM).1
  omega

/-- Gate incidence by activation. Shortestness clears the tail, and domination
together with a parity-changing detour activates the opposite support,
then propagates gate incidence over the nonedge-connected family.

Manuscript statement: `lem:gate`.
-/
theorem FixedTailContext.gate_incidence_of_activation {A M E : Set V}
    {d h a : V} {ε : ℕ} (H : FixedTailContext G A M d h ε)
    (hG : SquareFree G) (hEM : E ⊆ M)
    (hconn : NonedgeConnected G A)
    (hcontact : ∀ c ∈ A, HasContact G c M)
    (hpartner : ∀ c ∈ A, ∃ c' ∈ A, c≠c' ∧ ¬ G.Adj c c')
    (hcover : ∀ c ∈ A, supportIn G M c ⊆ E)
    (ha : a ∈ A) (P : InducedPath G a d)
    (hPE : P.interior ⊆ E)
    (hmin : ∀ c ∈ A, ∀ Q : InducedPath G c d,
      Q.interior ⊆ E → P.length ≤ Q.length) :
    ∀ c ∈ A, ∀ w ∈ supportIn G M c, ∀ i, 2 ≤ i → i ≤ P.length →
      w ≠ P.vertexAt i ∧ (G.Adj w (P.vertexAt i) ↔ i=2) := by
  have hL := P.two_le_length (H.refDistinct a ha) (H.refMisses a ha)
  have hPM := hPE.trans hEM
  obtain ⟨hclear,hfar⟩ := H.shortest_tail_clear hEM hcover P hPE hmin
  have hstep (c : V) (hc : c ∈ A) (e : V) (he : e ∈ A)
      (hne : c≠e) (hno : ¬ G.Adj c e)
      (w : V) (hw : w ∈ supportIn G M c) (hwg : G.Adj w (P.vertexAt 2))
      (z : V) (hz : z ∈ supportIn G M e) : G.Adj z (P.vertexAt 2) :=
    H.opposite_gate_complete hG ha hc he hne hno P hL hPM hclear hfar hw hz hwg
  have h1M := hPM (P.vertexAt_interior (by omega : 0<1) (by omega))
  have h1a : G.Adj a (P.vertexAt 1) := by
    have he := (P.vertexAt_adj_iff (Nat.zero_le _) (by omega : 1≤P.length)).2 (Or.inl rfl)
    rwa [P.vertexAt_zero] at he
  have h1g : G.Adj (P.vertexAt 1) (P.vertexAt 2) :=
    (P.vertexAt_adj_iff (by omega : 1≤P.length) hL).2 (Or.inl rfl)
  have hall := uniform_on_support_union (C:=fun w => G.Adj w (P.vertexAt 2))
    hconn hcontact hstep hpartner
    (P.vertexAt 1) ⟨h1M,a,ha,h1a.symm⟩ h1g
  intro c hc w hw i hi hil
  constructor
  · intro he
    exact hclear i hi hil c hc (he ▸ hw)
  · constructor
    · intro had
      by_contra hn
      exact hfar i (by omega) hil c hc w hw had
    · intro he
      rw [he]
      exact hall w ⟨hw.2,c,hc,hw.1.symm⟩

end EvenHoleFreeGraphs
