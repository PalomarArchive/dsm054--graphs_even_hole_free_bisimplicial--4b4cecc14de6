module

public import EvenHoleFreeGraphs.Defs
public import Mathlib.Tactic

/-! Elementary facts about holes: induced cycles given as injections `Fin n ↪ V`. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Index form of adjacency in a cycle, including the wraparound edge. -/
theorem cycle_adj_indices {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [SimpleGraph.cycleGraph_adj']
  by_cases hij : i < j
  · rw [Fin.coe_sub_iff_lt.mpr hij, Fin.sub_val_of_le hij.le]
    change i.val < j.val at hij
    omega
  · by_cases hji : j < i
    · rw [Fin.sub_val_of_le hji.le, Fin.coe_sub_iff_lt.mpr hji]
      change j.val < i.val at hji
      omega
    · have he : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rw [Fin.sub_val_of_le (le_refl i)]
      omega

omit [Fintype V] in
/-- No three vertices of a hole induce a triangle. -/
theorem hole_no_triangle {H : Set V} (hH : IsHole G H)
    {a b c : V} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  obtain ⟨n, hn, f, hr, hf⟩ := hH
  rw [← hr] at ha hb hc
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hc
  have hij := (cycle_adj_indices hn i j).1 ((hf i j).1 hab)
  have hjk := (cycle_adj_indices hn j k).1 ((hf j k).1 hbc)
  have hki := (cycle_adj_indices hn k i).1 ((hf k i).1 hca)
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  omega

/-- A hole meeting both sides of any vertex cut contains a crossing edge.
The proof is a direct induction along its cyclic indexing; it does not
assume any separate formalization of connectedness. -/
theorem hole_crosses_cut {H R : Set V} (hH : IsHole G H)
    (hin : (H ∩ R).Nonempty) (hout : (H \ R).Nonempty) :
    ∃ x ∈ H, ∃ y ∈ H, x ∈ R ∧ y ∉ R ∧ G.Adj x y := by
  classical
  by_contra hno
  obtain ⟨n, hn, f, hr, hf⟩ := hH
  have hmem (i : Fin n) : f i ∈ H := by
    rw [← hr]
    exact ⟨i, rfl⟩
  have hsame (i j : Fin n) (hij : G.Adj (f i) (f j)) :
      f i ∈ R ↔ f j ∈ R := by
    constructor
    · intro hi
      by_contra hj
      exact hno ⟨f i, hmem i, f j, hmem j, hi, hj, hij⟩
    · intro hj
      by_contra hi
      exact hno ⟨f j, hmem j, f i, hmem i, hj, hi, hij.symm⟩
  let zero : Fin n := ⟨0, by omega⟩
  have hall : ∀ (k : ℕ) (hk : k < n), f ⟨k, hk⟩ ∈ R ↔ f zero ∈ R := by
    intro k
    induction k with
    | zero =>
      intro hk
      rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hedge : (SimpleGraph.cycleGraph n).Adj
          (⟨k, hk'⟩ : Fin n) ⟨k + 1, hk⟩ :=
        (cycle_adj_indices hn _ _).2 (Or.inl rfl)
      exact (hsame _ _ ((hf _ _).2 hedge)).symm.trans (ih hk')
  obtain ⟨x, hx, hxR⟩ := hin
  obtain ⟨y, hy, hyR⟩ := hout
  rw [← hr] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact hyR ((hall j.val j.isLt).2 ((hall i.val i.isLt).1 hxR))

omit [Fintype V] in
/-- A hole in an EHF graph has odd length. Modulo-two formulation is
convenient for composing path lengths. -/
theorem hole_length_mod_two {n : ℕ} {H : Set V} (hG : EvenHoleFree G)
    (hH : IsHoleOfLength G n H) : n % 2 = 1 := by
  have hn := hH.1
  by_contra h
  have he : n = 2 * (n / 2) := by omega
  have hk : 2 ≤ n / 2 := by omega
  exact hG (n / 2) hk H (he ▸ hH)

end EvenHoleFreeGraphs
