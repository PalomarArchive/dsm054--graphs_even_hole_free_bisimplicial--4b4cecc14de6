module

public import EvenHoleFreeGraphs.Core.Holes
public import Mathlib.Tactic

/-! Rotation and reflection of cyclic indices and exact orientation of a hole edge. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Rotation of the cyclic indexing, expressed with a single subtraction
rather than variable-modulus arithmetic. -/
def rotateIndex {n : ℕ} (s i : Fin n) : Fin n :=
  ⟨if s.val + i.val < n then s.val + i.val else s.val + i.val - n,
    by
      have hs := s.isLt
      have hi := i.isLt
      split <;> omega⟩

/-- Rotation of cyclic indices is injective. -/
theorem rotateIndex_injective {n : ℕ} (s : Fin n) :
    Function.Injective (rotateIndex s) := by
  intro i j he
  have hv := congrArg Fin.val he
  change (if s.val + i.val < n then s.val + i.val else s.val + i.val - n) =
    (if s.val + j.val < n then s.val + j.val else s.val + j.val - n) at hv
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at hv <;> split at hv <;> omega

/-- Rotation of cyclic indices is surjective. -/
theorem rotateIndex_surjective {n : ℕ} (s : Fin n) :
    Function.Surjective (rotateIndex s) := by
  intro j
  let i : Fin n := ⟨if s.val ≤ j.val then j.val - s.val else n + j.val - s.val,
    by
      have hs := s.isLt
      have hj := j.isLt
      split <;> omega⟩
  refine ⟨i, Fin.ext ?_⟩
  have hs := s.isLt
  have hj := j.isLt
  change (if s.val + i.val < n then s.val + i.val else s.val + i.val - n) = j.val
  dsimp [i]
  split <;> split <;> omega

/-- Rotating position zero by `s` gives `s`. -/
theorem rotateIndex_zero {n : ℕ} (s : Fin n) (hn : 0 < n) :
    rotateIndex s (⟨0, hn⟩ : Fin n) = s := by
  apply Fin.ext
  simp [rotateIndex, s.isLt]

/-- Rotation preserves the cycle's adjacency relation, including the
edge between the last and first positions. -/
theorem rotateIndex_adj {n : ℕ} (hn : 4 ≤ n) (s i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj (rotateIndex s i) (rotateIndex s j) ↔
      (SimpleGraph.cycleGraph n).Adj i j := by
  rw [cycle_adj_indices hn, cycle_adj_indices hn]
  have hs := s.isLt
  have hi := i.isLt
  have hj := j.isLt
  simp only [rotateIndex]
  split <;> split <;> omega

/-- Rotate any cyclic enumeration without changing the represented hole. -/
def rotateEmbedding {n : ℕ} (f : Fin n ↪ V) (s : Fin n) : Fin n ↪ V :=
  ⟨fun i => f (rotateIndex s i), f.injective.comp (rotateIndex_injective s)⟩

omit [Fintype V] in
/-- A rotated enumeration has the same vertex set. -/
theorem rotateEmbedding_range {n : ℕ} (f : Fin n ↪ V) (s : Fin n) :
    Set.range (rotateEmbedding f s) = Set.range f := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨rotateIndex s i, hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := rotateIndex_surjective s j
    exact ⟨i, by change f (rotateIndex s i) = x; rw [hi]; exact hj⟩

/-- Reverse the cyclic orientation while fixing position zero. -/
def reflectCycleIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then 0 else n - i.val, by
    have hi := i.isLt
    split <;> omega⟩

/-- Reflection fixes position zero. -/
theorem reflectCycleIndex_zero {n : ℕ} (hn : 0 < n) :
    reflectCycleIndex (⟨0,hn⟩ : Fin n) = ⟨0,hn⟩ := by
  apply Fin.ext
  change (if (0 : ℕ) = 0 then 0 else n-0) = 0
  rw [ite_eq_left rfl]

/-- For a positive index `i`, reflection sends `i` to `n - i`. -/
theorem reflectCycleIndex_val_of_pos {n : ℕ} (i : Fin n)
    (hi : 0 < i.val) : (reflectCycleIndex i).val = n-i.val := by
  change (if i.val=0 then 0 else n-i.val) = n-i.val
  rw [ite_eq_right (by omega : i.val ≠ 0)]

/-- Reversing the cyclic orientation twice restores every index. -/
theorem reflectCycleIndex_involutive {n : ℕ} :
    Function.Involutive (reflectCycleIndex (n := n)) := by
  intro i
  have hi := i.isLt
  by_cases hz : i.val = 0
  · have he : i = (⟨0,by omega⟩ : Fin n) := Fin.ext hz
    rw [he,reflectCycleIndex_zero,reflectCycleIndex_zero]
  · have hv := reflectCycleIndex_val_of_pos i (by omega)
    have hp : 0 < (reflectCycleIndex i).val := by omega
    apply Fin.ext
    rw [reflectCycleIndex_val_of_pos _ hp,hv]
    omega

/-- Reflection of cyclic indices is injective. -/
theorem reflectCycleIndex_injective {n : ℕ} :
    Function.Injective (reflectCycleIndex (n := n)) :=
  reflectCycleIndex_involutive.injective

/-- Reflection preserves the cycle's adjacency relation. -/
theorem reflectCycleIndex_adj {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj (reflectCycleIndex i) (reflectCycleIndex j) ↔
      (SimpleGraph.cycleGraph n).Adj i j := by
  rw [cycle_adj_indices hn, cycle_adj_indices hn]
  have hi := i.isLt
  have hj := j.isLt
  simp only [reflectCycleIndex]
  split <;> split <;> omega

/-- Reflection of cyclic indices is surjective. -/
theorem reflectCycleIndex_surjective {n : ℕ} :
    Function.Surjective (reflectCycleIndex (n := n)) :=
  reflectCycleIndex_involutive.surjective

omit [Fintype V] in
/-- A cyclic embedding with a specified directed edge can be oriented
so its first two vertices are the specified endpoints. -/
theorem orient_hole_edge_exact {J : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    (f : Fin n ↪ V)
    (ha : ∀ i j, J.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    (i j : Fin n) (hij : J.Adj (f i) (f j)) :
    ∃ g : Fin n ↪ V,
      Set.range g = Set.range f ∧
      (∀ a b, J.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph n).Adj a b) ∧
      g ⟨0, by omega⟩ = f i ∧ g ⟨1, by omega⟩ = f j := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  let g := rotateEmbedding f i
  have hg : ∀ a b, J.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph n).Adj a b :=
    fun a b => (ha _ _).trans (rotateIndex_adj hn i a b)
  have hz : g z = f i := by
    change f (rotateIndex i z) = f i
    rw [show z = (⟨0, by omega⟩ : Fin n) from rfl, rotateIndex_zero]
  obtain ⟨t, ht⟩ := rotateIndex_surjective i j
  have htj : g t = f j := by
    change f (rotateIndex i t) = f j
    rw [ht]
  have hzt : J.Adj (g z) (g t) := by rwa [hz, htj]
  have htadj := (cycle_adj_indices hn z t).1 ((hg z t).1 hzt)
  have htv := t.isLt
  change 0+1 = t.val ∨ t.val+1 = 0 ∨
    (0 = 0 ∧ t.val+1 = n) ∨ (t.val = 0 ∧ 0+1 = n) at htadj
  have hc : t.val = 1 ∨ t.val+1 = n := by omega
  rcases hc with hc | hc
  · have he : t = o := Fin.ext hc
    exact ⟨g, (rotateEmbedding_range f i), hg, hz, (congrArg g he.symm).trans htj⟩
  · let r : Fin n ↪ Fin n := ⟨reflectCycleIndex, reflectCycleIndex_injective⟩
    let e := r.trans g
    have hrz : r z = z := by
      apply Fin.ext
      simp [r, reflectCycleIndex, z]
    have hro : r o = t := by
      apply Fin.ext
      change (if o.val = 0 then 0 else n-o.val) = t.val
      dsimp [o]
      omega
    refine ⟨e, ?_, fun a b => (hg _ _).trans (reflectCycleIndex_adj hn a b), ?_, ?_⟩
    · rw [← rotateEmbedding_range f i]
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨r a,rfl⟩
      · rintro ⟨a,ha⟩
        obtain ⟨j,hj⟩ := reflectCycleIndex_surjective a
        exact ⟨j,by change g (reflectCycleIndex j) = x; rw [hj]; exact ha⟩
    · change g (r z) = f i
      rwa [hrz]
    · change g (r o) = f j
      rwa [hro]


end EvenHoleFreeGraphs
