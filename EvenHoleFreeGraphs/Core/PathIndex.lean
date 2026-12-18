module

public import EvenHoleFreeGraphs.Core.PathGeometry

/-! Index access to induced paths. `vertexAt` returns the `i`-th vertex, clamped to
the last vertex, with lemmas for the ends, the interior, injectivity and
adjacency. Used by the joined-path, reversal and contact-convexity lemmas. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Extend the index of an induced path by clamping it to the last vertex.
All subsequent uses have indices in bounds. -/
def InducedPath.vertexAt {x y : V} (p : InducedPath G x y) (i : ℕ) : V :=
  p.vertices ⟨min i p.length, by have := min_le_right i p.length; omega⟩

/-- The clamped index `0` is the start vertex. -/
theorem InducedPath.vertexAt_zero {x y : V} (p : InducedPath G x y) :
    p.vertexAt 0 = x := by
  simpa [InducedPath.vertexAt] using p.first

/-- The clamped index `length` is the end vertex. -/
theorem InducedPath.vertexAt_last {x y : V} (p : InducedPath G x y) :
    p.vertexAt p.length = y := by
  simpa [InducedPath.vertexAt, Fin.last] using p.last

/-- Indices strictly between the two ends lie in the interior. -/
theorem InducedPath.vertexAt_interior {x y : V} (p : InducedPath G x y)
    {i : ℕ} (hi : 0 < i) (hil : i < p.length) :
    p.vertexAt i ∈ p.interior := by
  refine ⟨⟨min i p.length, by omega⟩, ?_, ?_, rfl⟩
  · simp [min_eq_left hil.le, hi]
  · simpa [min_eq_left hil.le]

/-- In-bounds indices name distinct vertices. -/
theorem InducedPath.vertexAt_inj {x y : V} (p : InducedPath G x y)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (he : p.vertexAt i = p.vertexAt j) : i = j := by
  have h := congrArg Fin.val (p.vertices.injective he)
  simpa [min_eq_left hi, min_eq_left hj] using h

/-- Two in-bounds indices are adjacent exactly when they are consecutive. -/
theorem InducedPath.vertexAt_adj_iff {x y : V} (p : InducedPath G x y)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.vertexAt i) (p.vertexAt j) ↔ i + 1 = j ∨ j + 1 = i := by
  simpa [InducedPath.vertexAt, min_eq_left hi, min_eq_left hj] using
    p.adj_iff ⟨min i p.length, by omega⟩ ⟨min j p.length, by omega⟩

/-- Every in-bounds index is in the support. -/
theorem InducedPath.vertexAt_mem_support {a b : V} (p : InducedPath G a b)
    (i : ℕ) : p.vertexAt i ∈ p.support := by
  exact ⟨⟨min i p.length, by have := min_le_right i p.length; omega⟩, rfl⟩

/-- Positive in-bounds indices avoid the start vertex. -/
theorem InducedPath.vertexAt_ne_start {a b : V} (p : InducedPath G a b)
    {i : ℕ} (hi : 0 < i) (hil : i ≤ p.length) : p.vertexAt i ≠ a := by
  intro h
  have he := p.vertexAt_inj hil (Nat.zero_le _) (h.trans p.vertexAt_zero.symm)
  omega

/-- The support of an indexed path consists exactly of its bounded
natural-number indices. -/
theorem InducedPath.mem_support_iff_index {a b v : V} (p : InducedPath G a b) :
    v ∈ p.support ↔ ∃ i : ℕ, i ≤ p.length ∧ p.vertexAt i = v := by
  constructor
  · rintro ⟨i,hi⟩
    have hil : i.val ≤ p.length := by have := i.isLt; omega
    refine ⟨i.val,hil,?_⟩
    change p.vertices ⟨min i.val p.length, _⟩ = v
    have he : (⟨min i.val p.length, by have := min_le_right i.val p.length; omega⟩ :
        Fin (p.length + 1)) = i :=
      Fin.ext (by change min i.val p.length = i.val; exact min_eq_left hil)
    rw [he]
    exact hi
  · rintro ⟨i,_,rfl⟩
    exact p.vertexAt_mem_support i

/-- Restatement of `mem_support_iff_index` using `vertexAt`. -/
theorem InducedPath.mem_support_iff_vertexAt {a b v : V}
    (p : InducedPath G a b) :
    v ∈ p.support ↔ ∃ i ≤ p.length, p.vertexAt i = v :=
  p.mem_support_iff_index

end EvenHoleFreeGraphs
