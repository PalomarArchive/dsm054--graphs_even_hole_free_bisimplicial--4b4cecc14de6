module

public import EvenHoleFreeGraphs.Core.Connectivity
public import EvenHoleFreeGraphs.Core.PathIndex

/-! Closed intervals of an induced path, indexed by distance from its initial
endpoint, are cut-connected, and their size is the number of their indices.
Used by the path-interval and cyclic-geometry lemmas. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A closed interval of a sequence with all forward edges is
cut-connected. This is a specialization of the indexed-tail lemma. -/
theorem cutConnected_nat_interval (v : ℕ → V) {l r : ℕ}
    (hlr : l ≤ r) (he : ∀ i, l ≤ i → i < r → G.Adj (v i) (v (i+1))) :
    CutConnected G {x | ∃ i : ℕ, l ≤ i ∧ i ≤ r ∧ v i = x} := by
  apply cutConnected_indexed_tail (d := 0)
    (fun i : Fin (r-l+1) => v (l+i.val)) (by omega)
  · intro x
    constructor
    · rintro ⟨i, hi, hir, rfl⟩
      refine ⟨⟨i-l, by omega⟩, Nat.zero_le _, ?_⟩
      change v (l+(i-l)) = v i
      congr 1
      omega
    · rintro ⟨i, _, rfl⟩
      exact ⟨l+i.val, by omega, by have := i.isLt; omega, rfl⟩
  · intro i j hij
    rw [← hij]
    have hj := j.isLt
    simpa only [Nat.add_assoc] using he (l+i.val) (by omega) (by omega)

/-- Inclusive interval of an induced path, indexed by edge distance
from its initial endpoint. -/
def InducedPath.interval {a b : V} (p : InducedPath G a b)
    (l r : ℕ) : Set V :=
  {v | ∃ i : ℕ, l ≤ i ∧ i ≤ r ∧ p.vertexAt i = v}

omit [Fintype V] in
/-- A closed interval of an induced path is cut-connected. -/
theorem InducedPath.interval_connected {a b : V} (p : InducedPath G a b)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ p.length) :
    CutConnected G (p.interval l r) := by
  apply cutConnected_nat_interval p.vertexAt hlr
  intro i hi hil
  exact (p.vertexAt_adj_iff (by omega) (by omega)).2 (Or.inl rfl)

omit [Fintype V] in
/-- A path interval is contained in the path's support. -/
theorem InducedPath.interval_subset_support {a b : V} (p : InducedPath G a b)
    (l r : ℕ) : p.interval l r ⊆ p.support := by
  rintro v ⟨i,_,_,rfl⟩
  exact p.vertexAt_mem_support i

omit [Fintype V] in
/-- Counting a path interval uses only injectivity of its indices. -/
theorem InducedPath.interval_ncard {a b : V} (P : InducedPath G a b)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ P.length) :
    (P.interval l r).ncard = r-l+1 := by
  let f : Fin (r-l+1) → V := fun i => P.vertexAt (l+i.val)
  have hf : Function.Injective f := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have he := P.vertexAt_inj (by omega : l+i.val ≤ P.length)
      (by omega : l+j.val ≤ P.length) h
    exact Fin.ext (by omega)
  have he : P.interval l r = Set.range f := by
    ext v
    constructor
    · rintro ⟨i,hi,hir,rfl⟩
      refine ⟨⟨i-l,by omega⟩,?_⟩
      change P.vertexAt (l+(i-l)) = P.vertexAt i
      congr 1
      omega
    · rintro ⟨i,rfl⟩
      exact ⟨l+i.val,by omega,by have := i.isLt; omega,rfl⟩
  rw [he,Set.ncard_range_of_injective hf]
  simp

end EvenHoleFreeGraphs
