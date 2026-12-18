module

public import EvenHoleFreeGraphs.Core.PathSplice
public import EvenHoleFreeGraphs.Core.PathIndex
public import EvenHoleFreeGraphs.Core.PathIntervals
public import EvenHoleFreeGraphs.Connectors.BridgeTrace
public import EvenHoleFreeGraphs.Core.LocalObstructions

/-! Contact convexity (generic). For a vertex v of M, the closed contacts
of v on an induced path P through M form a nonempty index interval.

The hypothesis is the parity-and-domination rule for every induced path
Q between the fixed terminals a and d whose interior lies in M: its
length has parity ε, and every vertex of M lies on Q or has a contact
with Q. This is the content of `ConnectorRule` (defined in `ContactRigidity`),
stated here in terms of the paths themselves. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- On a path, the closed contacts of a path vertex are its own index
and its two neighbouring indices, within the path. -/
theorem InducedPath.closedContact_vertexAt {a b : V} (P : InducedPath G a b)
    {r k : ℕ} (hr : r ≤ P.length) (hk : k ≤ P.length) :
    P.closedContact (P.vertexAt r) k ↔ r - 1 ≤ k ∧ k ≤ r + 1 := by
  unfold InducedPath.closedContact
  constructor
  · rintro (he | hadj)
    · have := P.vertexAt_inj hk hr he
      exact ⟨by omega, by omega⟩
    · rcases (P.vertexAt_adj_iff hr hk).1 hadj with h | h
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    by_cases hkr : k = r
    · exact Or.inl (by rw [hkr])
    · exact Or.inr ((P.vertexAt_adj_iff hr hk).2 (by omega))

omit [Fintype V] in
/-- Contact interval of a vertex of M on an induced path through M.

Manuscript statement: `lem:convexity`.
-/
theorem closedContact_interval (hG : SquareFree G) {M : Set V} {a d : V} {ε : ℕ}
    (hrule : ∀ Q : InducedPath G a d, Q.interior ⊆ M →
      Q.length % 2 = ε ∧ ∀ m ∈ M, m ∈ Q.support ∨ HasContact G m Q.support)
    (P : InducedPath G a d) (hP : P.interior ⊆ M) {v : V} (hv : v ∈ M) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ P.length ∧
      ∀ k, k ≤ P.length → (P.closedContact v k ↔ i ≤ k ∧ k ≤ j) := by
  classical
  by_cases hon : v ∈ P.support
  · -- On the path: the contacts of P.vertexAt r are r-1, r, r+1, clipped.
    obtain ⟨r, hr, hrv⟩ := P.mem_support_iff_index.1 hon
    subst hrv
    refine ⟨r - 1, min (r + 1) P.length, by omega, min_le_right _ _, ?_⟩
    intro k hk
    rw [P.closedContact_vertexAt hr hk]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
  · -- Off the path: v has a contact on P by domination.
    obtain ⟨t, ht, hvt⟩ := ((hrule P hP).2 v hv).resolve_left hon
    obtain ⟨p, hp, hpv⟩ := P.mem_support_iff_index.1 ht
    have hpc : P.closedContact v p := Or.inr (by rw [hpv]; exact hvt)
    have hex : ∃ k, k ≤ P.length ∧ P.closedContact v k := ⟨p, hp, hpc⟩
    -- Off the path, every contact is an adjacency.
    have hadjOf : ∀ k, k ≤ P.length → P.closedContact v k → G.Adj v (P.vertexAt k) := by
      intro k _ hc
      rcases hc with he | ha
      · exact absurd (show v ∈ P.support by rw [← he]; exact P.vertexAt_mem_support k) hon
      · exact ha
    -- Least and greatest contact indices.
    obtain ⟨i, hiSpec, hiMin⟩ : ∃ i, (i ≤ P.length ∧ P.closedContact v i) ∧
        ∀ k, k < i → ¬ (k ≤ P.length ∧ P.closedContact v k) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    obtain ⟨j, hjC, hjL, hjMax⟩ : ∃ j, P.closedContact v j ∧ j ≤ P.length ∧
        ∀ k, j < k → k ≤ P.length → ¬ P.closedContact v k :=
      ⟨Nat.findGreatest (fun k => P.closedContact v k) P.length,
        Nat.findGreatest_spec hp hpc, Nat.findGreatest_le _,
        fun k hk hkL => Nat.findGreatest_is_greatest hk hkL⟩
    have hiLe : i ≤ p := by
      by_contra hlt
      exact hiMin p (by omega) ⟨hp, hpc⟩
    have hpj : p ≤ j := by
      by_contra hlt
      exact hjMax p (by omega) hp hpc
    have hlo : ∀ k, k ≤ P.length → P.closedContact v k → i ≤ k := by
      intro k hk hc
      by_contra hlt
      exact hiMin k (by omega) ⟨hk, hc⟩
    have hhi : ∀ k, k ≤ P.length → P.closedContact v k → k ≤ j := by
      intro k hk hc
      by_contra hlt
      exact hjMax k (by omega) hk hc
    have hbounds : ∀ k, k ≤ P.length → G.Adj v (P.vertexAt k) → i ≤ k ∧ k ≤ j :=
      fun k hk ha => ⟨hlo k hk (Or.inr ha), hhi k hk (Or.inr ha)⟩
    -- Interior contacts, between the extreme contacts i and j.
    have gap : ∀ k, i < k → k < j → P.closedContact v k := by
      intro k hik hkj
      have hij2 : i + 2 ≤ j := by omega
      obtain ⟨Q, hQL, hQsupp, hQint, _⟩ :=
        P.splice_singleton_extremes hij2 hjL hon
          (hadjOf i hiSpec.1 hiSpec.2) (hadjOf j hjL hjC) hbounds
      have hQM : Q.interior ⊆ M := by
        intro x hx
        rcases hQint hx with (h | h) | h
        · exact hP (P.interval_subset_interior (by norm_num) (by omega) h)
        · rw [Set.mem_singleton_iff] at h
          rw [h]
          exact hv
        · exact hP (P.interval_subset_interior (by omega) (by omega) h)
      have hparQ := (hrule Q hQM).1
      have hparP := (hrule P hP).1
      have hevenDiff : (j - i) % 2 = 0 := by omega
      -- Domination of an interior index r with i+2 ≤ r ≤ j-2 by Q.
      have hdom : ∀ r, i + 2 ≤ r → r + 2 ≤ j → P.closedContact v r := by
        intro r hr1 hr2
        have hrM : P.vertexAt r ∈ M := hP (P.vertexAt_interior (by omega) (by omega))
        rcases (hrule Q hQM).2 (P.vertexAt r) hrM with hin | hcont
        · -- vertexAt r cannot lie on Q: its index is strictly inside (i,j).
          exfalso
          rcases hQsupp hin with (⟨k, hk1, hk2, hk⟩ | he) | ⟨k, hk1, hk2, hk⟩
          · have := P.vertexAt_inj (by omega) (by omega) hk
            omega
          · rw [Set.mem_singleton_iff] at he
            exact hon (by rw [← he]; exact P.vertexAt_mem_support r)
          · have := P.vertexAt_inj (by omega) (by omega) hk
            omega
        · obtain ⟨t, ht, hadj⟩ := hcont
          rcases hQsupp ht with (⟨k, hk1, hk2, hk⟩ | he) | ⟨k, hk1, hk2, hk⟩
          · exfalso
            rw [← hk] at hadj
            rcases (P.vertexAt_adj_iff (by omega) (by omega)).1 hadj with h | h <;> omega
          · rw [Set.mem_singleton_iff] at he
            rw [he] at hadj
            exact Or.inr hadj.symm
          · exfalso
            rw [← hk] at hadj
            rcases (P.vertexAt_adj_iff (by omega) (by omega)).1 hadj with h | h <;> omega
      -- Contacts at i+2 and j-2 (the ends of the square arguments).
      have hi2 : P.closedContact v (i + 2) := by
        by_cases e : i + 2 = j
        · rw [e]
          exact hjC
        · exact hdom (i + 2) le_rfl (by omega)
      have hj2 : P.closedContact v (j - 2) := by
        by_cases e : j - 2 = i
        · rw [e]
          exact hiSpec.2
        · exact hdom (j - 2) (by omega) (by omega)
      -- A missing contact between two contacts at distance two gives a square.
      have fill (r : ℕ) (hr : r + 2 ≤ P.length)
          (hleft : P.closedContact v r)
          (hright : P.closedContact v (r + 2)) :
          P.closedContact v (r + 1) := by
        by_contra hc
        exact hG v (P.vertexAt r) (P.vertexAt (r + 1))
          (P.vertexAt (r + 2))
          (fun e => hon (by rw [e]; exact P.vertexAt_mem_support (r + 1)))
          (fun e => by
            have := P.vertexAt_inj (by omega) (by omega) e
            omega)
          (hadjOf r (by omega) hleft)
          ((P.vertexAt_adj_iff (by omega) (by omega)).2 (Or.inl rfl))
          ((P.vertexAt_adj_iff (by omega) (by omega)).2 (Or.inl (by omega)))
          (hadjOf (r + 2) hr hright).symm
          (fun h => hc (Or.inr h))
          (fun h => by
            rcases (P.vertexAt_adj_iff (by omega) (by omega)).1 h with h | h <;> omega)
      by_cases h1 : k = i + 1
      · rw [h1]
        exact fill i (by omega) hiSpec.2 hi2
      by_cases h2 : k + 1 = j
      · rw [show k = j - 2 + 1 by omega]
        apply fill (j - 2) (by omega) hj2
        rw [show j - 2 + 2 = j by omega]
        exact hjC
      exact hdom k (by omega) (by omega)
    refine ⟨i, j, by omega, hjL, ?_⟩
    intro k hk
    constructor
    · intro hc
      exact ⟨hlo k hk hc, hhi k hk hc⟩
    · rintro ⟨hik, hkj⟩
      rcases Nat.eq_or_lt_of_le hik with e | hlt
      · rw [← e]
        exact hiSpec.2
      rcases Nat.eq_or_lt_of_le hkj with e' | hlt'
      · rw [e']
        exact hjC
      exact gap k hlt hlt'

end EvenHoleFreeGraphs
