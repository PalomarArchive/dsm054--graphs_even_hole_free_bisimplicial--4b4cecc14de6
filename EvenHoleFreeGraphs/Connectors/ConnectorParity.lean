module

public import EvenHoleFreeGraphs.Core.CyclicGeometry
public import EvenHoleFreeGraphs.Core.ArcClosure
public import EvenHoleFreeGraphs.Core.JoinedPathParity

/-! Connector contacts and parity of an induced connector joined to a rim arc. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Every vertex of a positive-length connector through M is
outside H. Its adjacency to a hole vertex is determined entirely
by its two endpoints. -/
theorem connector_vertex_outside {H : Set V} {x y : V}
    (p : InducedPath G x y) (hx : x ∉ H) (hy : y ∉ H)
    (hM : p.interior ⊆ antineighborhood G H)
    (i : ℕ) (hi : i ≤ p.length) : p.vertexAt i ∉ H := by
  by_cases h0 : i=0
  · rw [h0,p.vertexAt_zero]
    exact hx
  by_cases hl : i=p.length
  · rw [hl,p.vertexAt_last]
    exact hy
  exact (hM (p.vertexAt_interior (by omega) (by omega))).1

omit [Fintype V] in
/-- A positive-length connector through `M` contacts a hole vertex `t` at index `i`
exactly when `i` is an end with the corresponding end adjacent to `t`. -/
theorem connector_vertex_contact {H : Set V} {x y : V}
    (p : InducedPath G x y) (hp : 1 ≤ p.length)
    (hM : p.interior ⊆ antineighborhood G H)
    (i : ℕ) (hi : i ≤ p.length) {t : V} (ht : t ∈ H) :
    G.Adj (p.vertexAt i) t ↔
      (i=0 ∧ G.Adj x t) ∨ (i=p.length ∧ G.Adj y t) := by
  by_cases h0 : i=0
  · rw [h0,p.vertexAt_zero]
    have hn : 0 ≠ p.length := by omega
    simp [hn]
  by_cases hl : i=p.length
  · rw [hl,p.vertexAt_last]
    have hn : p.length ≠ 0 := by omega
    simp [hn]
  have hm := hM (p.vertexAt_interior (i := i) (by omega) (by omega))
  simp [h0,hl,hm.2 t ht]

omit [Fintype V] in
/-- Glue a connector to either orientation of an arc, retaining the exact
length and support of the induced hole. The total length is at least four. -/
theorem connector_arc_hole_exact {H : Set V} {x y : V}
    (p : InducedPath G x y) (hp : 1 ≤ p.length)
    (hx : x ∉ H) (hy : y ∉ H) (hM : p.interior ⊆ antineighborhood G H)
    {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f = H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) (hspan : r+2 ≤ n+l)
    (rev : Bool)
    (hxc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj x (arcVertex (by omega : 0<n) f i) ↔ i = (if rev then r else l)))
    (hyc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj y (arcVertex (by omega : 0<n) f i) ↔ i = (if rev then l else r)))
    (hN : 4 ≤ p.length+(r-l)+2) :
    IsHoleOfLength G (p.length+(r-l)+2)
      (p.support ∪ holeArc (by omega : 0<n) f l r) := by
  obtain ⟨a,b,A,hAL,hAS,hxA,hyA⟩ :=
    exists_contacted_arc_path hn f ha hlr hr hspan rev hxc hyc
  have hAH (j : ℕ) : A.vertexAt j ∈ H := by
    apply holeArc_subset (by omega : 0<n) f hf l r
    rw [← hAS]
    exact A.vertexAt_mem_support j
  have hset : {v | ∃ j ≤ A.length, A.vertexAt j=v} = A.support := by
    ext v
    exact A.mem_support_iff_index.symm
  have hh := joined_paths_hole p hp A.vertexAt A.length
    (fun i hi j hj h => A.vertexAt_inj hi hj h)
    (fun i hi j hj => A.vertexAt_adj_iff hi hj)
    (fun i hi j hj he => connector_vertex_outside p hx hy hM i hi
      (he.symm ▸ hAH j))
    (by
      intro i hi j hj
      rw [connector_vertex_contact p hp hM i hi (hAH j),hxA j hj,hyA j hj])
    (by omega)
  rw [hset,hAS,hAL] at hh
  exact hh

omit [Fintype V] in
/-- Parity of the same connector and arc, including the triangle case. -/
theorem connector_arc_odd {H : Set V} {x y : V}
    (hG : EvenHoleFree G) (p : InducedPath G x y) (hp : 1 ≤ p.length)
    (hx : x ∉ H) (hy : y ∉ H) (hM : p.interior ⊆ antineighborhood G H)
    {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f = H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) (hspan : r+2 ≤ n+l)
    (rev : Bool)
    (hxc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj x (arcVertex (by omega : 0<n) f i) ↔ i = (if rev then r else l)))
    (hyc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj y (arcVertex (by omega : 0<n) f i) ↔ i = (if rev then l else r))) :
    (p.length+(r-l)+2)%2 = 1 := by
  by_cases hN : 4 ≤ p.length+(r-l)+2
  · exact hole_length_mod_two hG
      (connector_arc_hole_exact p hp hx hy hM hn f hf ha hlr hr hspan rev hxc hyc hN)
  · omega

end EvenHoleFreeGraphs
