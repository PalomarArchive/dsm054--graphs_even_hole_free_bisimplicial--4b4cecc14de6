module

public import EvenHoleFreeGraphs.Hole.CloneClique

/-! An exact-support hole obtained by closing an induced cyclic arc
with one external vertex. It is imported by `Hole/LargeAttachmentSectors.lean`,
which uses it in `pyramid_conflict_protecting_sector`. The arc indexing allows
endpoint n. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- An exterior vertex `b` seeing exactly the two endpoints `l` and `r` of a rim arc closes that arc into a hole with `b`. -/
theorem closed_arc_hole {H : Set V} {b : V}
    {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f = H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    (hb : b ∉ H) {l r : ℕ} (hlr : l+2 ≤ r) (hr : r ≤ n)
    (hspan : r+2 ≤ n+l)
    (hc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj b (arcVertex (by omega : 0<n) f i) ↔ i=l ∨ i=r)) :
    IsHole G (insert b (holeArc (by omega : 0<n) f l r)) := by
  exact ⟨_,closed_arc_hole_exact hn f ha (by rw [hf]; exact hb)
    hlr hr hspan hc⟩

end EvenHoleFreeGraphs
