module

public import EvenHoleFreeGraphs.Core.JoinedPathParity
public import EvenHoleFreeGraphs.Core.FirstTargetPath
public import EvenHoleFreeGraphs.Core.PathReversal
public import EvenHoleFreeGraphs.Core.PathParity

/-! Vertex-based joined-path parity. Applications can specify the
matching endpoint contacts on the support instead of proving
the corresponding arithmetic index equations. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A clamped in-bounds index hits the start vertex only at index `0`. -/
theorem InducedPath.vertexAt_eq_start_iff {a b : V}
    (P : InducedPath G a b) {i : ℕ} (hi : i≤P.length) :
    P.vertexAt i=a ↔ i=0 := by
  constructor
  · intro h
    exact P.vertexAt_inj hi (Nat.zero_le _) (h.trans P.vertexAt_zero.symm)
  · rintro rfl
    exact P.vertexAt_zero

omit [Fintype V] in
/-- A clamped in-bounds index hits the end vertex only at index `length`. -/
theorem InducedPath.vertexAt_eq_end_iff {a b : V}
    (P : InducedPath G a b) {i : ℕ} (hi : i≤P.length) :
    P.vertexAt i=b ↔ i=P.length := by
  constructor
  · intro h
    exact P.vertexAt_inj hi le_rfl (h.trans P.vertexAt_last.symm)
  · rintro rfl
    exact P.vertexAt_last

omit [Fintype V] in
/-- Two disjoint paths joined at matching ends have odd total
cycle length. This is the vertex-based interface to the indexed
joined-path construction. -/
theorem joined_induced_paths_odd (hG : EvenHoleFree G)
    {s t y k : V} (P : InducedPath G s t) (A : InducedPath G y k)
    (hp : 1≤P.length) (_ha : 1≤A.length)
    (hd : Disjoint P.support A.support)
    (hc : ∀ v∈P.support, ∀ w∈A.support,
      G.Adj v w ↔ (v=s ∧ w=y) ∨ (v=t ∧ w=k)) :
    (P.length+A.length+2)%2=1 := by
  apply joined_paths_odd hG P hp A.vertexAt A.length
  · intro i hi j hj h
    exact A.vertexAt_inj hi hj h
  · intro i hi j hj
    exact A.vertexAt_adj_iff hi hj
  · intro i hi j hj he
    exact Set.disjoint_left.mp hd (P.vertexAt_mem_support i)
      (he.symm ▸ A.vertexAt_mem_support j)
  · intro i hi j hj
    rw [hc _ (P.vertexAt_mem_support i) _ (A.vertexAt_mem_support j),
      P.vertexAt_eq_start_iff hi,P.vertexAt_eq_end_iff hi,
      A.vertexAt_eq_start_iff hj,A.vertexAt_eq_end_iff hj]

omit [Fintype V] in
/-- An external edge whose two ends meet just the corresponding
ends of a path forces even path length. -/
theorem path_odd_closure_even (hG : EvenHoleFree G)
    {s t y k : V} (P : InducedPath G s t)
    (hp : 1≤P.length) (hyk : G.Adj y k)
    (hy : y∉P.support) (hk : k∉P.support)
    (hY : ∀ v∈P.support, G.Adj v y ↔ v=s)
    (hK : ∀ v∈P.support, G.Adj v k ↔ v=t) :
    P.length%2=0 := by
  classical
  let w (i : ℕ) := if i=0 then y else k
  have h := joined_paths_odd hG P hp w 1
    (by
      intro i hi j hj he
      interval_cases i <;> interval_cases j <;> simp_all [w,hyk.ne])
    (by
      intro i hi j hj
      interval_cases i <;> interval_cases j <;> simp [w,hyk,hyk.symm])
    (by
      intro i hi j hj he
      interval_cases j
      · apply hy
        have hw : w 0 = y := by simp [w]
        rw [← hw, ← he]
        exact P.vertexAt_mem_support i
      · apply hk
        have hw : w 1 = k := by simp [w]
        rw [← hw, ← he]
        exact P.vertexAt_mem_support i)
    (by
      intro i hi j hj
      interval_cases j
      · simpa [w] using (hY _ (P.vertexAt_mem_support i)).trans
          (P.vertexAt_eq_start_iff hi)
      · simpa [w] using (hK _ (P.vertexAt_mem_support i)).trans
          (P.vertexAt_eq_end_iff hi))
  omega

omit [Fintype V] in
/-- Replacing that external edge by an induced two-edge path,
whose middle vertex misses the whole original path, instead
forces odd path length. -/
theorem path_even_closure_odd (hG : EvenHoleFree G)
    {s t y f k : V} (P : InducedPath G s t)
    (hp : 1≤P.length) (hyf : G.Adj y f) (hfk : G.Adj f k)
    (hyk : y≠k) (hno : ¬ G.Adj y k)
    (hy : y∉P.support) (hf : f∉P.support) (hk : k∉P.support)
    (hY : ∀ v∈P.support, G.Adj v y ↔ v=s)
    (hK : ∀ v∈P.support, G.Adj v k ↔ v=t)
    (hF : ∀ v∈P.support, ¬ G.Adj v f) :
    P.length%2=1 := by
  obtain ⟨A,hAL,hAI⟩ := exists_two_edge_path hyf hfk hyk hno
  have h := joined_induced_paths_odd hG P A hp (by omega)
    (Set.disjoint_left.mpr (by
      intro v hv hw
      rcases A.support_endpoint_or_interior hw with he|he|he
      · exact hy (he ▸ hv)
      · exact hk (he ▸ hv)
      · rw [hAI] at he
        exact hf ((show v=f from he) ▸ hv)))
    (by
      intro v hv w hw
      rcases A.support_endpoint_or_interior hw with he|he|he
      · subst w
        rw [hY v hv]
        simp [hyk]
      · subst w
        rw [hK v hv]
        simp [hyk,ne_comm]
      · rw [hAI] at he
        have he' : w=f := he
        subst w
        have hfy : f≠y := hyf.ne.symm
        have hfk' : f≠k := hfk.ne
        simp [hF v hv,hfy,hfk'])
  omega

end EvenHoleFreeGraphs
