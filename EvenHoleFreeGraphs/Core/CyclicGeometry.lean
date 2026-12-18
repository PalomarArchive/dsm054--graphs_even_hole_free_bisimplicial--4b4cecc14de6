module

public import EvenHoleFreeGraphs.Core.ConnectedInterval
public import EvenHoleFreeGraphs.Core.CycleIndex
public import EvenHoleFreeGraphs.Core.Theta

/-! Cyclic index and interval geometry shared by the attachment and
decomposition arguments. Linear intervals omit the repeated position n;
cyclic arcs permit that position. Rotation is supplied by Core.CycleIndex. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Position of natural index `i` in a cyclic enumeration of length `n`:
`i` itself if `i < n`, and `0` otherwise, so the repeated index `n` denotes position `0`. -/
def arcIndex {n : ℕ} (hn : 0 < n) (i : ℕ) : Fin n :=
  if h : i < n then ⟨i,h⟩ else ⟨0,hn⟩

/-- The vertex at natural index `i` of the enumeration `f`, via `arcIndex`. -/
def arcVertex {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V) (i : ℕ) : V :=
  f (arcIndex hn i)

/-- Value of `arcIndex`: `i` when `i < n`, else `0`. -/
theorem arcIndex_val {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (arcIndex hn i).val = if i < n then i else 0 := by
  simp only [arcIndex]
  split <;> rfl

omit [Fintype V] in
/-- On indices `< n`, `arcVertex` agrees with the enumeration `f`. -/
theorem arcVertex_fin {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V) (i : Fin n) :
    arcVertex hn f i.val = f i := by
  change f (arcIndex hn i.val) = f i
  congr 1
  apply Fin.ext
  rw [arcIndex_val,ite_eq_left i.isLt]

omit [Fintype V] in
/-- The repeated index `n` denotes the initial vertex. -/
theorem arcVertex_end {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V) :
    arcVertex hn f n = arcVertex hn f 0 := by
  change f (arcIndex hn n) = f (arcIndex hn 0)
  congr 1
  apply Fin.ext
  rw [arcIndex_val,arcIndex_val,ite_eq_right (by omega),ite_eq_left hn]

/-- The vertices of the arc of a hole with natural indices in `[l, r]`. -/
def holeArc {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V) (l r : ℕ) : Set V :=
  {x | ∃ i : ℕ, l ≤ i ∧ i ≤ r ∧ arcVertex hn f i = x}

omit [Fintype V] in
/-- An arc of a hole lies in the hole's vertex set. -/
theorem holeArc_subset {H : Set V} {n : ℕ} (hn : 0 < n)
    (f : Fin n ↪ V) (hf : Set.range f = H) (l r : ℕ) :
    holeArc hn f l r ⊆ H := by
  rintro x ⟨i,_,_,rfl⟩
  rw [← hf]
  exact ⟨arcIndex hn i,rfl⟩

omit [Fintype V] in
/-- An arc of a hole is cut-connected. -/
theorem holeArc_connected {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    CutConnected G (holeArc (by omega : 0<n) f l r) := by
  apply cutConnected_nat_interval _ hlr
  intro i _ hi
  change G.Adj (f (arcIndex (by omega) i)) (f (arcIndex (by omega) (i+1)))
  apply (ha _ _).2
  rw [cycle_adj_indices hn,arcIndex_val,arcIndex_val]
  split <;> split <;> omega

omit [Fintype V] in
/-- Arcs separated by a gap of at least two positions are disjoint and anticomplete. -/
theorem holeArcs_separated {n : ℕ} (hn : 4 ≤ n)
    (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r p q : ℕ} (hgap : r+2 ≤ p) (hwrap : q+2 ≤ n+l) (hq : q ≤ n) :
    Disjoint (holeArc (by omega : 0<n) f l r) (holeArc (by omega : 0<n) f p q) ∧
      Anticomplete G (holeArc (by omega : 0<n) f l r) (holeArc (by omega : 0<n) f p q) := by
  constructor
  · apply Set.disjoint_left.mpr
    rintro x ⟨i,hi,hir,he⟩ ⟨j,hj,hjq,hf⟩
    have h := congrArg Fin.val (f.injective (he.trans hf.symm))
    change (arcIndex (by omega : 0<n) i).val = (arcIndex (by omega : 0<n) j).val at h
    rw [arcIndex_val,arcIndex_val] at h
    split at h <;> split at h <;> omega
  · rintro x ⟨i,hi,hir,rfl⟩ y ⟨j,hj,hjq,rfl⟩ hadj
    have h := (cycle_adj_indices hn _ _).1 ((ha _ _).1 hadj)
    change (arcIndex (by omega : 0<n) i).val+1 = (arcIndex (by omega : 0<n) j).val ∨
      (arcIndex (by omega : 0<n) j).val+1 = (arcIndex (by omega : 0<n) i).val ∨
      ((arcIndex (by omega : 0<n) i).val=0 ∧ (arcIndex (by omega : 0<n) j).val+1=n) ∨
      ((arcIndex (by omega : 0<n) j).val=0 ∧ (arcIndex (by omega : 0<n) i).val+1=n) at h
    simp only [arcIndex_val] at h
    by_cases hi' : i<n <;> by_cases hj' : j<n <;>
      simp only [hi',hj',ite_true,ite_false] at h <;> omega

omit [Fintype V] in
/-- An arc of length at most n-2, even when its last index is n,
is an induced path (including singleton arcs). -/
theorem arcVertex_inj_on {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V)
    {l r i j : ℕ} (hr : r ≤ n) (hspan : r < n+l)
    (hi : l ≤ i) (hi' : i ≤ r) (hj : l ≤ j) (hj' : j ≤ r)
    (he : arcVertex hn f i = arcVertex hn f j) : i=j := by
  have h := congrArg Fin.val (f.injective he)
  change (arcIndex hn i).val = (arcIndex hn j).val at h
  simp only [arcIndex_val] at h
  by_cases hi'' : i<n <;> by_cases hj'' : j<n <;>
    simp only [hi'',hj'',ite_true,ite_false] at h <;> omega

omit [Fintype V] in
/-- Inside a short arc, two arc vertices are adjacent exactly when their indices are consecutive. -/
theorem arcVertex_adj_on {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r i j : ℕ} (hr : r ≤ n) (hspan : r+2 ≤ n+l)
    (hi : l ≤ i) (hi' : i ≤ r) (hj : l ≤ j) (hj' : j ≤ r) :
    G.Adj (arcVertex (by omega : 0<n) f i) (arcVertex (by omega : 0<n) f j) ↔
      i+1=j ∨ j+1=i := by
  change G.Adj (f (arcIndex _ i)) (f (arcIndex _ j)) ↔ _
  rw [ha,cycle_adj_indices hn]
  simp only [arcIndex_val]
  by_cases hi'' : i<n <;> by_cases hj'' : j<n <;>
    simp only [hi'',hj'',ite_true,ite_false,true_and] <;> omega

omit [Fintype V] in
/-- Adjacency on the non-repeated part of a cyclic enumeration.
Unlike arcVertex_adj_on, this includes the wraparound edge. -/
theorem arcVertex_adj_cycle {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    G.Adj (arcVertex (by omega : 0 < n) f i)
      (arcVertex (by omega : 0 < n) f j) ↔
      i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = n) ∨
      (j = 0 ∧ i + 1 = n) := by
  unfold arcVertex
  rw [ha, cycle_adj_indices hn, arcIndex_val, arcIndex_val,
    ite_eq_left hi, ite_eq_left hj]

/-- A linear interval `[l, r]` of a cyclic enumeration. -/
def holeInterval {n : ℕ} (f : Fin n ↪ V) (l r : ℕ) : Set V :=
  {x | ∃ i : Fin n, l ≤ i.val ∧ i.val ≤ r ∧ f i = x}

omit [Fintype V] in
/-- A linear interval of an enumeration lies in its vertex set. -/
theorem holeInterval_subset {H : Set V} {n : ℕ} (f : Fin n ↪ V)
    (hf : Set.range f = H) (l r : ℕ) : holeInterval f l r ⊆ H := by
  rintro x ⟨i,_,_,rfl⟩
  rw [← hf]
  exact ⟨i,rfl⟩

omit [Fintype V] in
/-- A linear interval is a cyclic arc as long as its right index
is strictly less than n. The strict bound is essential: the cyclic
index n denotes the repeated initial vertex. -/
theorem holeInterval_eq_arc {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V)
    {l r : ℕ} (hr : r < n) :
    holeInterval f l r = holeArc hn f l r := by
  ext x
  constructor
  · rintro ⟨i,hi,hir,he⟩
    exact ⟨i.val,hi,hir,(arcVertex_fin hn f i).trans he⟩
  · rintro ⟨i,hi,hir,he⟩
    let j : Fin n := ⟨i,by omega⟩
    refine ⟨j,hi,hir,?_⟩
    exact (arcVertex_fin hn f j).symm.trans he

omit [Fintype V] in
/-- A linear interval of an enumeration is cut-connected. -/
theorem holeInterval_connected {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < n) :
    CutConnected G (holeInterval f l r) := by
  rw [holeInterval_eq_arc (by omega : 0 < n) f hr]
  exact holeArc_connected hn f ha hlr hr.le

/-- A cyclic arc omitting at least one vertex in its complement is
an induced path if its complementary edge gap is at least two.
The explicit length is retained for attachment parity certificates. -/
def inducedPath_of_arc {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) (hspan : r+2 ≤ n+l) :
    InducedPath G (arcVertex (by omega : 0 < n) f l)
      (arcVertex (by omega : 0 < n) f r) where
  length := r-l
  vertices := ⟨fun i => arcVertex (by omega : 0 < n) f (l+i.val), by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have h := arcVertex_inj_on (by omega : 0 < n) f
      (l := l) (r := r) hr (by omega)
      (by omega : l ≤ l+i.val) (by omega : l+i.val ≤ r)
      (by omega : l ≤ l+j.val) (by omega : l+j.val ≤ r) he
    exact Fin.ext (by omega)⟩
  first := by
    change arcVertex _ f (l+0) = arcVertex _ f l
    rw [Nat.add_zero]
  last := by
    change arcVertex _ f (l+(r-l)) = arcVertex _ f r
    rw [Nat.add_sub_of_le hlr]
  adj_iff := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    change G.Adj (arcVertex _ f (l+i.val)) (arcVertex _ f (l+j.val)) ↔ _
    rw [arcVertex_adj_on hn f ha (l := l) (r := r) hr hspan
      (by omega : l ≤ l+i.val) (by omega : l+i.val ≤ r)
      (by omega : l ≤ l+j.val) (by omega : l+j.val ≤ r)]
    omega

omit [Fintype V] in
/-- `inducedPath_of_arc` evaluates at index `i` to the arc vertex at `l + i`. -/
theorem inducedPath_of_arc_vertexAt {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) (hspan : r+2 ≤ n+l)
    {i : ℕ} (hi : i ≤ r-l) :
    (inducedPath_of_arc hn f ha hlr hr hspan).vertexAt i =
      arcVertex (by omega : 0 < n) f (l+i) := by
  change arcVertex _ f (l+min i (r-l)) = arcVertex _ f (l+i)
  rw [min_eq_left hi]

end EvenHoleFreeGraphs
