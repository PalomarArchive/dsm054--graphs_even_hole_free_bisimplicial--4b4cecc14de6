module

public import EvenHoleFreeGraphs.Core.PathOperations
public import Mathlib.Data.Finset.Max

/-! Exact natural-index path certificates and last-contact selection.
These helpers work without any protector or parity hypothesis. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Realize an indexed path and retain all its indices, not just its
support. This is useful when a whole family shares an unchanged tail. -/
theorem exists_indexed_path_exact {x y : V} (L : ℕ) (v : ℕ → V)
    (hfirst : v 0 = x) (hlast : v L = y)
    (hinj : ∀ i ≤ L, ∀ j ≤ L, v i = v j → i = j)
    (hadj : ∀ i ≤ L, ∀ j ≤ L, G.Adj (v i) (v j) ↔ i+1=j ∨ j+1=i) :
    ∃ P : InducedPath G x y, P.length = L ∧
      ∀ i ≤ L, P.vertexAt i = v i := by
  let f : Fin (L+1) → V := fun i => v i.val
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext (hinj i.val (by have := i.isLt; omega)
      j.val (by have := j.isLt; omega) he)
  let P : InducedPath G x y := {
    length := L
    vertices := ⟨f,hf⟩
    first := hfirst
    last := hlast
    adj_iff := fun i j => hadj i.val (by have := i.isLt; omega)
      j.val (by have := j.isLt; omega)
  }
  refine ⟨P,rfl,?_⟩
  intro i hi
  change v (min i L) = v i
  rw [min_eq_left hi]

/-- Maximum index satisfying a predicate on a nonempty bounded interval. -/
theorem exists_last_index {lo hi : ℕ} {C : ℕ → Prop}
    (hex : ∃ i, lo ≤ i ∧ i ≤ hi ∧ C i) :
    ∃ j, lo ≤ j ∧ j ≤ hi ∧ C j ∧
      ∀ k, j < k → k ≤ hi → ¬ C k := by
  classical
  let s := (Finset.range (hi+1)).filter (fun i => lo ≤ i ∧ C i)
  have hs : s.Nonempty := by
    obtain ⟨i,hil,hih,hC⟩ := hex
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hil,hC⟩⟩
  let j := s.max' hs
  have hj := Finset.mem_filter.mp (Finset.max'_mem s hs)
  have hjhi : j < hi+1 := Finset.mem_range.mp hj.1
  refine ⟨j,hj.2.1,by omega,hj.2.2,?_⟩
  intro k hjk hk hC
  have hk' : k ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,hC⟩
  have hle := Finset.le_max' s k hk'
  change k ≤ j at hle
  omega

/-- Replace the beginning of a path by one external vertex, attaching
it to its last contact. The exact tail and its length are retained.
The contact may be at the original terminal. -/
theorem InducedPath.attach_last_contact {a d x : V} (P : InducedPath G a d)
    {j : ℕ} (hj : j ≤ P.length)
    (hout : ∀ i, j ≤ i → i ≤ P.length → x ≠ P.vertexAt i)
    (hcontact : G.Adj x (P.vertexAt j))
    (hmiss : ∀ i, j < i → i ≤ P.length → ¬ G.Adj x (P.vertexAt i)) :
    ∃ Q : InducedPath G x d, Q.length = P.length-j+1 ∧
      (∀ i, 0 < i → i ≤ Q.length → Q.vertexAt i = P.vertexAt (j+i-1)) := by
  classical
  let L := P.length-j+1
  let v (i : ℕ) := if i=0 then x else P.vertexAt (j+i-1)
  have hb (i : ℕ) (hi : i ≤ L) (hpos : 0 < i) :
      j ≤ j+i-1 ∧ j+i-1 ≤ P.length := by dsimp [L] at hi; omega
  have hstart : v 0 = x := by simp [v]
  have hend : v L = d := by
    have hL : L ≠ 0 := by dsimp [L]; omega
    have he : j+L-1=P.length := by dsimp [L]; omega
    simp [v,hL,he,P.vertexAt_last]
  obtain ⟨Q,hQ,hidx⟩ := exists_indexed_path_exact L v hstart hend
    (by
      intro i hi k hk he
      by_cases hi0 : i=0 <;> by_cases hk0 : k=0
      · omega
      · rw [show v i=x by simp [v,hi0],show v k=P.vertexAt (j+k-1) by simp [v,hk0]] at he
        exact False.elim (hout _ (hb k hk (by omega)).1 (hb k hk (by omega)).2 he)
      · rw [show v i=P.vertexAt (j+i-1) by simp [v,hi0],show v k=x by simp [v,hk0]] at he
        exact False.elim (hout _ (hb i hi (by omega)).1 (hb i hi (by omega)).2 he.symm)
      · simp only [v,ite_eq_right hi0,ite_eq_right hk0] at he
        have he' := P.vertexAt_inj (hb i hi (by omega)).2 (hb k hk (by omega)).2 he
        omega)
    (by
      intro i hi k hk
      by_cases hi0 : i=0 <;> by_cases hk0 : k=0
      · subst i; subst k; simp [v]
      · subst i
        simp only [v,ite_eq_left rfl,ite_eq_right hk0]
        have hkpos : 0 < k := by omega
        have hbound := hb k hk hkpos
        by_cases hk1 : k=1
        · subst k
          simpa using hcontact
        · have hn := hmiss (j+k-1) (by omega) hbound.2
          exact ⟨fun h => False.elim (hn h),fun h => by omega⟩
      · subst k
        simp only [v,ite_eq_left rfl,ite_eq_right hi0]
        rw [G.symm.iff]
        have hipos : 0 < i := by omega
        have hbound := hb i hi hipos
        by_cases hi1 : i=1
        · subst i
          simpa using hcontact
        · have hn := hmiss (j+i-1) (by omega) hbound.2
          exact ⟨fun h => False.elim (hn h),fun h => by omega⟩
      · simp only [v,ite_eq_right hi0,ite_eq_right hk0]
        rw [P.vertexAt_adj_iff (hb i hi (by omega)).2 (hb k hk (by omega)).2]
        omega)
  refine ⟨Q,hQ,?_⟩
  intro i hi hil
  rw [hidx i (by omega)]
  simp [v,show i≠0 by omega]

/-- A vertex outside a path, adjacent to its first vertex and missing
all later vertices, can be prepended. The old indices shift by one. -/
theorem InducedPath.prepend_external [Fintype V] {x y a : V} (P : InducedPath G x y)
    (hout : a ∉ P.support) (ha : G.Adj a x)
    (hmiss : ∀ i, 0 < i → i ≤ P.length → ¬ G.Adj a (P.vertexAt i)) :
    ∃ Q : InducedPath G a y, Q.length = P.length+1 ∧
      ∀ i, 0 < i → i ≤ Q.length → Q.vertexAt i = P.vertexAt (i-1) := by
  obtain ⟨Q,hQ,hidx⟩ := P.attach_last_contact (j := 0) (Nat.zero_le _)
    (fun i _ _ he => hout (by rw [he]; exact P.vertexAt_mem_support i))
    (by rw [P.vertexAt_zero]; exact ha) hmiss
  refine ⟨Q,by omega,?_⟩
  intro i hi hil
  simpa only [Nat.zero_add] using hidx i hi hil


end EvenHoleFreeGraphs
