module

public import EvenHoleFreeGraphs.Connectors.SupportFamilies
public import EvenHoleFreeGraphs.Core.PathSplice
public import EvenHoleFreeGraphs.Core.FirstTargetPath

/-! Direct gate incidence for a joint-shortest connector of length at least three.
Shortestness clears the tail; one-edge prefix parity propagates completeness to
the gate across the nonedge-connected family. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Inserting one vertex increases the cardinality by at most one. -/
private theorem insert_card_le (v : V) (S : Set V) :
    (insert v S).ncard ≤ S.ncard+1 := by
  classical
  by_cases hv : v ∈ S
  · rw [Set.insert_eq_of_mem hv]
    omega
  · rw [Set.ncard_insert_of_notMem hv]

/-- An induced path inside `S` has at most `|S|` vertices. -/
private theorem path_length_add_one_le {a b : V} (P : InducedPath G a b)
    {S : Set V} (hP : P.support ⊆ S) : P.length+1 ≤ S.ncard := by
  have hcard : P.support.ncard = P.length+1 := by
    unfold InducedPath.support
    rw [Set.ncard_range_of_injective P.vertices.injective]
    simp
  rw [← hcard]
  exact Set.ncard_le_ncard hP

/-- The tail of a jointly shortest connector from index two on avoids every
support `supportIn G M c` of a starting attachment `c`, and from index three on
has no edges to those supports. This uses only shortestness, not parity.

Manuscript statement: `lem:gate`.
-/
theorem FixedTailContext.shortest_tail_clear {A M E : Set V}
    {d h a : V} {ε : ℕ} (_H : FixedTailContext G A M d h ε)
    (_hEM : E ⊆ M) (hcover : ∀ c ∈ A, supportIn G M c ⊆ E)
    (P : InducedPath G a d) (hPE : P.interior ⊆ E)
    (hmin : ∀ c ∈ A, ∀ Q : InducedPath G c d,
      Q.interior ⊆ E → P.length ≤ Q.length) :
    (∀ i, 2 ≤ i → i ≤ P.length → ∀ c ∈ A,
      P.vertexAt i ∉ supportIn G M c) ∧
    (∀ i, 3 ≤ i → i ≤ P.length → ∀ c ∈ A,
      ∀ w ∈ supportIn G M c, ¬ G.Adj w (P.vertexAt i)) := by
  have tail_mem (i : ℕ) (hi : 2 ≤ i) (hil : i ≤ P.length)
      {z : V} (hz : z ∈ P.interval i P.length) (hzd : z ≠ d) : z ∈ E := by
    obtain ⟨j,hij,hj,hjz⟩ := hz
    have hjlt : j < P.length := by
      by_contra hn
      have he : j=P.length := by omega
      rw [he,P.vertexAt_last] at hjz
      exact hzd hjz.symm
    exact hjz ▸ hPE (P.vertexAt_interior (by omega) hjlt)
  have shorten (i : ℕ) (hi : 2 ≤ i) (hil : i ≤ P.length)
      (c : V) (hc : c ∈ A) (W : Set V)
      (hW : CutConnected G W) (hcW : c ∈ W) (hdW : d ∈ W)
      (hWE : W ⊆ insert c (insert d E))
      (hWcard : W.ncard ≤ P.length) : False := by
    obtain ⟨Q,hQ⟩ := exists_inducedPath_in_cutConnected hW hcW hdW
    have hQI : Q.interior ⊆ E := by
      intro z hz
      have hzS : z ∈ Q.support := by
        obtain ⟨k,_,_,hk⟩ := hz
        exact ⟨k,hk⟩
      rcases hWE (hQ hzS) with he|(he|he)
      · exact False.elim (Q.interior_ne_left hz he)
      · exact False.elim (Q.interior_ne_right hz he)
      · exact he
    have hlen := path_length_add_one_le Q hQ
    have := hmin c hc Q hQI
    omega
  constructor
  · intro i hi hil c hc hw
    let T := P.interval i P.length
    let W := insert c T
    have hT : CutConnected G T := P.interval_connected hil le_rfl
    have hW : CutConnected G W :=
      hT.insert_contact ⟨P.vertexAt i,⟨i,le_rfl,hil,rfl⟩,hw.1⟩
    have hdT : d ∈ T := ⟨P.length,hil,le_rfl,P.vertexAt_last⟩
    have hcard := P.interval_ncard hil le_rfl
    have hcard' := insert_card_le c T
    apply shorten i hi hil c hc W hW (Or.inl rfl) (Or.inr hdT)
    · rintro z (he|hz)
      · exact Or.inl he
      · by_cases hzd : z=d
        · exact Or.inr (Or.inl hzd)
        · exact Or.inr (Or.inr (tail_mem i hi hil hz hzd))
    ·
      change T.ncard = P.length-i+1 at hcard
      change W.ncard ≤ T.ncard+1 at hcard'
      omega
  · intro i hi hil c hc w hw had
    let T := P.interval i P.length
    let W := insert c (insert w T)
    have hT : CutConnected G T := P.interval_connected hil le_rfl
    have hW : CutConnected G W :=
      (hT.insert_contact (show HasContact G w T from
        ⟨P.vertexAt i,⟨i,le_rfl,hil,rfl⟩,had⟩)).insert_contact
        ⟨w,Or.inl rfl,hw.1⟩
    have hdT : d ∈ T := ⟨P.length,hil,le_rfl,P.vertexAt_last⟩
    have hcard := P.interval_ncard hil le_rfl
    have hcard' := insert_card_le w T
    have hcard'' := insert_card_le c (insert w T)
    apply shorten i (by omega) hil c hc W hW (Or.inl rfl) (Or.inr (Or.inr hdT))
    · rintro z (he|(he|hz))
      · exact Or.inl he
      · exact Or.inr (Or.inr (he.symm ▸ hcover c hc hw))
      · by_cases hzd : z=d
        · exact Or.inr (Or.inl hzd)
        · exact Or.inr (Or.inr (tail_mem i (by omega) hil hz hzd))
    · change T.ncard = P.length-i+1 at hcard
      change W.ncard ≤ (insert w T).ncard+1 at hcard''
      omega

end EvenHoleFreeGraphs
