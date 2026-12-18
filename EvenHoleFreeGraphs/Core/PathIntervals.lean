module

public import EvenHoleFreeGraphs.Core.ConnectedInterval
public import EvenHoleFreeGraphs.Core.PathOperations
public import EvenHoleFreeGraphs.Core.Theta

/-! Disjoint and anticomplete intervals of an induced path, connectedness of its
interior, and the first and last contacts of a vertex. Used by the
contact-convexity, path-splice and five-wheel arguments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- An interval strictly inside the ends lies in the interior. -/
theorem InducedPath.interval_subset_interior {a b : V} (P : InducedPath G a b)
    {l r : ℕ} (hl : 0 < l) (hr : r < P.length) :
    P.interval l r ⊆ P.interior := by
  rintro x ⟨k,hkl,hkr,rfl⟩
  exact P.vertexAt_interior (by omega) (by omega)

omit [Fintype V] in
/-- Intervals `[l, r]` and `[s, t]` with `r < s` are disjoint. -/
theorem InducedPath.interval_disjoint_ordered {a b : V} (P : InducedPath G a b)
    {l r s t : ℕ} (hrs : r < s) (ht : t ≤ P.length) :
    Disjoint (P.interval l r) (P.interval s t) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,hi,hir,hix⟩ ⟨j,hj,hjt,hjx⟩
  have he := P.vertexAt_inj (by omega : i ≤ P.length)
    (by omega : j ≤ P.length) (hix.trans hjx.symm)
  omega

omit [Fintype V] in
/-- Intervals `[l, r]` and `[s, t]` with `r + 2 ≤ s` have no edges between them. -/
theorem InducedPath.interval_anticomplete_ordered {a b : V} (P : InducedPath G a b)
    {l r s t : ℕ} (hrs : r+2 ≤ s) (ht : t ≤ P.length) :
    Anticomplete G (P.interval l r) (P.interval s t) := by
  rintro x ⟨i,hi,hir,rfl⟩ y ⟨j,hj,hjt,rfl⟩ h
  have he := (P.vertexAt_adj_iff (by omega : i ≤ P.length)
    (by omega : j ≤ P.length)).1 h
  omega

omit [Fintype V] in
/-- The interior of an induced path is connected, including the
vacuous empty-interior case. -/
theorem _root_.EvenHoleFreeGraphs.InducedPath.interior_cutConnected {x y : V}
    (P : InducedPath G x y) : CutConnected G P.interior := by
  by_cases h : 2≤P.length
  · have he : P.interior=P.interval 1 (P.length-1) := by
      ext z
      constructor
      · intro hz
        obtain ⟨k,hk,hkL,he⟩ := P.exists_interior_offset hz
        exact ⟨k,by omega,by omega,he⟩
      · rintro ⟨k,hk,hkL,rfl⟩
        exact P.vertexAt_interior (by omega) (by omega)
    rw [he]
    exact P.interval_connected (by omega) (by omega)
  · intro R hhit hclosed
    obtain ⟨z,hz,_⟩ := hhit
    obtain ⟨k,hk,hkL,_⟩ := P.exists_interior_offset hz
    omega

omit [Fintype V] in
/-- The first and last contacts of a vertex missing both path ends
are interior indices, and every contact lies between them. -/
theorem InducedPath.interior_contact_extremes {a b v : V}
    (P : InducedPath G a b) (hc : HasContact G v P.support)
    (ha : ¬ G.Adj v a) (hb : ¬ G.Adj v b) :
    ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ j < P.length ∧
      G.Adj v (P.vertexAt i) ∧ G.Adj v (P.vertexAt j) ∧
      (∀ k ≤ P.length, G.Adj v (P.vertexAt k) → i ≤ k ∧ k ≤ j) := by
  classical
  obtain ⟨z,hz,hvz⟩ := hc
  obtain ⟨k,hk,hkz⟩ := P.mem_support_iff_index.mp hz
  have hkv : G.Adj v (P.vertexAt k) := by rwa [hkz]
  let F (r : ℕ) := r ≤ P.length ∧ G.Adj v (P.vertexAt r)
  have hex : ∃ r, F r := ⟨k,hk,hkv⟩
  let i := Nat.find hex
  let j := Nat.findGreatest (fun r => G.Adj v (P.vertexAt r)) P.length
  have hi := Nat.find_spec hex
  have hj : j ≤ P.length := Nat.findGreatest_le _
  have hjc : G.Adj v (P.vertexAt j) :=
    Nat.findGreatest_spec (P := fun r => G.Adj v (P.vertexAt r)) hk hkv
  have hbounds (r : ℕ) (hr : r ≤ P.length) (h : G.Adj v (P.vertexAt r)) :
      i ≤ r ∧ r ≤ j := by
    refine ⟨Nat.find_min' hex ⟨hr,h⟩,?_⟩
    by_contra hn
    exact Nat.findGreatest_is_greatest (by omega : j < r) hr h
  have hi0 : 0 < i := by
    by_contra hn
    have h : i=0 := by omega
    have had : G.Adj v (P.vertexAt i) := hi.2
    rw [h,P.vertexAt_zero] at had
    exact ha had
  have hjL : j < P.length := by
    by_contra hn
    have h : j=P.length := by omega
    exact hb (by rwa [h,P.vertexAt_last] at hjc)
  exact ⟨i,j,hi0,(hbounds i hi.1 hi.2).2,hjL,hi.2,hjc,hbounds⟩

end EvenHoleFreeGraphs
