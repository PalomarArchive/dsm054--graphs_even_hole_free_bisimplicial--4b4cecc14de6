module

public import EvenHoleFreeGraphs.Hole.CounterexampleData
public import EvenHoleFreeGraphs.Hole.DominatingConnectors
public import EvenHoleFreeGraphs.Core.IndexedConnector
public import EvenHoleFreeGraphs.Core.PathReversal

/-! Normalized rim indexing and its reversal fixing the hat edge
setwise. All leaf bases can be made the last leaf base along the
complementary rim path. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A hole enumerated with the common hat edge at positions 0 and 1. -/
structure HatRim (G : SimpleGraph V) (H : Set V) where
  n : ℕ
  hn : 4 ≤ n
  f : Fin n ↪ V
  range_eq : Set.range f=H
  adj_iff : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j
  hat : TwoBase G H (f ⟨0,by omega⟩) (f ⟨1,by omega⟩)

omit [Fintype V] in
/-- A hole with a hat attachment carries a hat rim structure. -/
theorem exists_hatRim {H : Set V} (hH : IsHole G H)
    (hy : (originalY G H).Nonempty) : Nonempty (HatRim G H) := by
  obtain ⟨y,s,t,hy⟩ := hy
  obtain ⟨n,hn,f,hf,ha⟩ := hH
  have hs := hy.2.1
  have ht := hy.2.2.1
  rw [← hf] at hs ht
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have hadj : G.Adj (f i) (f j) := by rw [hi,hj]; exact hy.2.2.2.1
  obtain ⟨g,hg,hga,h0,h1⟩ := orient_hole_edge_exact hn f ha i j hadj
  refine ⟨⟨n,hn,g,hg.trans hf,hga,?_⟩⟩
  rw [h0,h1,hi,hj]
  exact ⟨y,hy⟩

/-- Reflect the complementary long rim path, interchanging the
two hat endpoints. -/
def hatReflectIndex {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : Fin n :=
  rotateIndex (⟨1,by omega⟩ : Fin n) (reflectCycleIndex i)

/-- The rim-index reflection swaps `0` and `1` and sends `i ≥ 2` to `n+1-i`. -/
theorem hatReflectIndex_val {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (hatReflectIndex hn i).val =
      if i.val ≤ 1 then 1-i.val else n+1-i.val := by
  have hi := i.isLt
  by_cases hz : i.val=0
  · have he : i=⟨0,by omega⟩ := Fin.ext hz
    rw [he,hatReflectIndex,reflectCycleIndex_zero,rotateIndex_zero] ; rfl
  · unfold hatReflectIndex
    have h := reflectCycleIndex_val_of_pos i (by omega)
    change (if 1+(reflectCycleIndex i).val < n then
      1+(reflectCycleIndex i).val else 1+(reflectCycleIndex i).val-n)=_
    rw [h]
    split <;> split <;> omega

/-- The rim-index reflection is an involution. -/
theorem hatReflectIndex_involutive {n : ℕ} (hn : 4 ≤ n) :
    Function.Involutive (hatReflectIndex hn) := by
  intro i
  apply Fin.ext
  rw [hatReflectIndex_val,hatReflectIndex_val]
  have hi := i.isLt
  split <;> split <;> omega

/-- The rim-index reflection preserves cycle adjacency. -/
theorem hatReflectIndex_adj {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj (hatReflectIndex hn i) (hatReflectIndex hn j) ↔
      (SimpleGraph.cycleGraph n).Adj i j :=
  (rotateIndex_adj hn _ _ _).trans (reflectCycleIndex_adj hn i j)

/-- Reverse the normalized rim, preserving its vertex set and the
unordered common hat edge. -/
def HatRim.reflect {H : Set V} (R : HatRim G H) : HatRim G H := by
  let e : Fin R.n ↪ Fin R.n := ⟨hatReflectIndex R.hn,
    (hatReflectIndex_involutive R.hn).injective⟩
  let g := e.trans R.f
  have hg : Set.range g=H := by
    refine Eq.trans ?_ R.range_eq
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e i,congrArg R.f (hatReflectIndex_involutive R.hn i)⟩
  have h0 : g ⟨0,by have := R.hn; omega⟩=R.f ⟨1,by have := R.hn; omega⟩ := by
    apply congrArg R.f
    apply Fin.ext
    rw [show (e ⟨0,by have := R.hn; omega⟩).val =
      (hatReflectIndex R.hn ⟨0,by have := R.hn; omega⟩).val from rfl,
      hatReflectIndex_val]
    simp
  have h1 : g ⟨1,by have := R.hn; omega⟩=R.f ⟨0,by have := R.hn; omega⟩ := by
    apply congrArg R.f
    apply Fin.ext
    rw [show (e ⟨1,by have := R.hn; omega⟩).val =
      (hatReflectIndex R.hn ⟨1,by have := R.hn; omega⟩).val from rfl,
      hatReflectIndex_val]
    simp
  refine ⟨R.n,R.hn,g,hg,fun i j => (R.adj_iff _ _).trans
    (hatReflectIndex_adj R.hn i j),?_⟩
  rw [h0,h1]
  obtain ⟨y,hy⟩ := R.hat
  exact ⟨y,hy.1,hy.2.2.1,hy.2.1,hy.2.2.2.1.symm,
    fun h hh => (hy.2.2.2.2 h hh).trans or_comm⟩
omit [Fintype V] in
/-- All leaf bases avoid the hat edge. -/
theorem HatRim.leaf_index_ge_two {H : Set V} (R : HatRim G H)
    (c : AttachmentGeometry G H) {x : V} {i : Fin R.n}
    (hx : LeafAt G H x (R.f i)) : 2 ≤ i.val := by
  have hno := c.hat_base_not_oneBase _ _ R.hat
  have hb : OneBase G H (R.f i) := ⟨x,Or.inl hx⟩
  by_contra hn
  have hi : i.val=0 ∨ i.val=1 := by omega
  rcases hi with hi|hi
  · have he : i=⟨0,by have := R.hn; omega⟩ := Fin.ext hi
    exact hno.1 (he ▸ hb)
  · have he : i=⟨1,by have := R.hn; omega⟩ := Fin.ext hi
    exact hno.2 (he ▸ hb)

omit [Fintype V] in
/-- Two different leaf indices differ by one, since their bases
are adjacent and avoid the hat edge. -/
theorem HatRim.leaf_indices_adjacent {H : Set V} (R : HatRim G H)
    (c : AttachmentGeometry G H) {x y : V} {i j : Fin R.n}
    (hx : LeafAt G H x (R.f i)) (hy : LeafAt G H y (R.f j))
    (hne : i≠j) : i.val+1=j.val ∨ j.val+1=i.val := by
  have hi := R.leaf_index_ge_two c hx
  have hj := R.leaf_index_ge_two c hy
  have h := c.oneBase_clique (show OneBase G H (R.f i) from ⟨x,Or.inl hx⟩)
    (show OneBase G H (R.f j) from ⟨y,Or.inl hy⟩)
    (fun he => hne (R.f.injective he))
  have he := (cycle_adj_indices R.hn i j).1 ((R.adj_iff i j).1 h)
  omega

/-- Given any leaf, choose a normalized orientation in which its
base is the farthest leaf base. At most two adjacent bases exist,
so reversing the complementary path suffices. -/
theorem HatRim.exists_farthest_orientation {H : Set V} (R : HatRim G H)
    (c : AttachmentGeometry G H) {x : V} {k : Fin R.n}
    (hx : LeafAt G H x (R.f k)) :
    ∃ T : HatRim G H, ∃ i : Fin T.n, LeafAt G H x (T.f i) ∧
      2 ≤ i.val ∧ ∀ j : Fin T.n, (∃ v, LeafAt G H v (T.f j)) →
        1 ≤ j.val ∧ j.val ≤ i.val := by
  classical
  have hk := R.leaf_index_ge_two c hx
  by_cases hmax : ∀ j : Fin R.n, (∃ v, LeafAt G H v (R.f j)) → j.val ≤ k.val
  · refine ⟨R,k,hx,hk,?_⟩
    rintro j ⟨v,hv⟩
    exact ⟨by have := R.leaf_index_ge_two c hv; omega,hmax j ⟨v,hv⟩⟩
  · have hex : ∃ j : Fin R.n, ∃ v, LeafAt G H v (R.f j) ∧ k.val < j.val := by
      by_contra h
      apply hmax
      rintro j ⟨v,hv⟩
      by_contra h'
      exact h ⟨j,v,hv,by omega⟩
    obtain ⟨j,v,hv,hkj⟩ := hex
    have hmin (t : Fin R.n) (ht : ∃ w, LeafAt G H w (R.f t)) : k.val ≤ t.val := by
      by_contra hn
      obtain ⟨w,hw⟩ := ht
      have hne : t≠j := fun he => by
        have := congrArg Fin.val he
        omega
      have hadj := R.leaf_indices_adjacent c hw hv hne
      omega
    let T := R.reflect
    let i := hatReflectIndex R.hn k
    have hxi : LeafAt G H x (T.f i) := by
      change LeafAt G H x (R.f (hatReflectIndex R.hn i))
      rw [show hatReflectIndex R.hn i=k from hatReflectIndex_involutive R.hn k]
      exact hx
    refine ⟨T,i,hxi,T.leaf_index_ge_two c hxi,?_⟩
    rintro t ⟨w,hw⟩
    -- The reflected rim has definitionally the same order.
    -- Normalize the index type before passing its values to arithmetic.
    change Fin R.n at t
    have ht : 2 ≤ t.val := T.leaf_index_ge_two c hw
    have hwt : LeafAt G H w (R.f (hatReflectIndex R.hn t)) := hw
    have hle := hmin (hatReflectIndex R.hn t) ⟨w,hwt⟩
    have htformula : (hatReflectIndex R.hn t).val = R.n+1-t.val := by
      rw [hatReflectIndex_val,ite_eq_right (by omega : ¬ t.val ≤ 1)]
    have hkformula : (hatReflectIndex R.hn k).val = R.n+1-k.val := by
      rw [hatReflectIndex_val,ite_eq_right (by omega : ¬ k.val ≤ 1)]
    have hle' : k.val ≤ R.n+1-t.val := by
      rw [← htformula]
      exact hle
    have htl : t.val < R.n := t.isLt
    have hkl : k.val < R.n := k.isLt
    have hti : t.val ≤ R.n+1-k.val := by omega
    refine ⟨by omega,?_⟩
    change t.val ≤ (hatReflectIndex R.hn k).val
    rw [hkformula]
    exact hti

/-- Every hat-to-leaf connector through M dominates M, without an
orientation hypothesis.

Manuscript statement: `lem:hat-leaf`.
-/
theorem hat_leaf_connector_dominates {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hH : IsHole G H) (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (D : HoleCounterexampleData G H)
    {y x : V} (hy : y ∈ originalY G H) (hx : x ∈ originalX G H)
    (P : InducedPath G y x) (hP : P.interior ⊆ antineighborhood G H) :
    ∀ m ∈ antineighborhood G H, m ∈ P.support ∨ HasContact G m P.support := by
  classical
  obtain ⟨R⟩ := exists_hatRim hH D.hats
  obtain ⟨a,ha⟩ := hx
  have hmem := ha.2.1
  rw [← R.range_eq] at hmem
  obtain ⟨k,hk⟩ := hmem
  have hxk : LeafAt G H x (R.f k) := hk.symm ▸ ha
  obtain ⟨T,i,hxi,hi,hmax⟩ := R.exists_farthest_orientation D.claims hxk
  have hd := farthest_leaf_connector_dominates hG hsmall hbad D.claims
    T.hn T.f T.range_eq T.adj_iff T.hat i hi hmax hy hxi P hP
  intro m hm
  by_contra hn
  have hmP : m ∈ antineighborhood G P.support :=
    ⟨fun h => hn (Or.inl h),fun t ht h => hn (Or.inr ⟨t,ht,h⟩)⟩
  exact Set.disjoint_left.mp hd hm hmP

omit [Fintype V] in
/-- Membership in the hat set from membership in the range. -/
theorem HatRim.mem_of_range {G : SimpleGraph V} {H : Set V} (R : HatRim G H) {x : V}
    (hx : x ∈ Set.range R.f) : x ∈ H := by
  rwa [R.range_eq] at hx

end EvenHoleFreeGraphs
