module

public import EvenHoleFreeGraphs.Core.PathIndex
public import EvenHoleFreeGraphs.Core.Holes

/-! The common exact-support, exact-length matching-endpoint hole
certificate. The second path may be a singleton. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- An induced path `p` and a second sequence `w 0, …, w d` meeting it only at
matching ends form a hole of length `p.length + d + 2` with vertex set
`p.support ∪ {w j}`. The second path may be a singleton (`d = 0`). -/
theorem joined_paths_hole {x y : V}
    (p : InducedPath G x y) (hp : 1 ≤ p.length)
    (w : ℕ → V) (d : ℕ)
    (hwinj : ∀ i ≤ d, ∀ j ≤ d, w i = w j → i = j)
    (hwadj : ∀ i ≤ d, ∀ j ≤ d,
      G.Adj (w i) (w j) ↔ i+1=j ∨ j+1=i)
    (hdis : ∀ i ≤ p.length, ∀ j ≤ d, p.vertexAt i ≠ w j)
    (hcross : ∀ i ≤ p.length, ∀ j ≤ d,
      G.Adj (p.vertexAt i) (w j) ↔
        (i=0 ∧ j=0) ∨ (i=p.length ∧ j=d))
    (hN : 4 ≤ p.length+d+2) :
    IsHoleOfLength G (p.length+d+2)
      (p.support ∪ {v | ∃ j ≤ d, w j = v}) := by
  classical
  let m := p.length
  let N := m+d+2
  let f : Fin N → V := fun i =>
    if i.val ≤ m then p.vertexAt i.val else w (N-1-i.val)
  have hfP (i : Fin N) (hi : i.val ≤ m) :
      f i = p.vertexAt i.val := ite_eq_left hi
  have hfW (i : Fin N) (hi : m < i.val) :
      f i = w (N-1-i.val) := ite_eq_right (by omega)
  have hwbound (i : Fin N) (hi : m < i.val) :
      N-1-i.val ≤ d := by
    have hb := i.isLt
    dsimp [N] at *
    omega
  have hinj : Function.Injective f := by
    intro i j h
    by_cases hi : i.val ≤ m
    · by_cases hj : j.val ≤ m
      · rw [hfP i hi,hfP j hj] at h
        exact Fin.ext (p.vertexAt_inj hi hj h)
      · rw [hfP i hi,hfW j (by omega)] at h
        exact False.elim (hdis _ hi _ (hwbound j (by omega)) h)
    · by_cases hj : j.val ≤ m
      · rw [hfW i (by omega),hfP j hj] at h
        exact False.elim (hdis _ hj _ (hwbound i (by omega)) h.symm)
      · rw [hfW i (by omega),hfW j (by omega)] at h
        have he := hwinj _ (hwbound i (by omega)) _ (hwbound j (by omega)) h
        have hib := i.isLt
        have hjb := j.isLt
        exact Fin.ext (by omega)
  let e : Fin N ↪ V := ⟨f,hinj⟩
  have hhole : IsHoleOfLength G N (Set.range e) := by
    refine ⟨hN,e,rfl,?_⟩
    intro i j
    change G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph N).Adj i j
    rw [cycle_adj_indices hN]
    have hib := i.isLt
    have hjb := j.isLt
    have hm : 1 ≤ m := hp
    have htot : N=m+d+2 := rfl
    by_cases hi : i.val ≤ m
    · by_cases hj : j.val ≤ m
      · rw [hfP i hi,hfP j hj,p.vertexAt_adj_iff hi hj]
        omega
      · rw [hfP i hi,hfW j (by omega),hcross _ hi _ (hwbound j (by omega))]
        change ((i.val=0 ∧ N-1-j.val=0) ∨
          (i.val=m ∧ N-1-j.val=d)) ↔ _
        omega
    · by_cases hj : j.val ≤ m
      · rw [hfW i (by omega),hfP j hj,G.symm.iff,
          hcross _ hj _ (hwbound i (by omega))]
        change ((j.val=0 ∧ N-1-i.val=0) ∨
          (j.val=m ∧ N-1-i.val=d)) ↔ _
        omega
      · rw [hfW i (by omega),hfW j (by omega),
          hwadj _ (hwbound i (by omega)) _ (hwbound j (by omega))]
        omega
  have hsupport : Set.range e = p.support ∪ {v | ∃ j ≤ d, w j = v} := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      change f i ∈ p.support ∪ _
      by_cases hi : i.val ≤ m
      · rw [hfP i hi]
        exact Or.inl (p.vertexAt_mem_support _)
      · rw [hfW i (by omega)]
        exact Or.inr ⟨N-1-i.val,hwbound i (by omega),rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨j,hj,rfl⟩)
      · have hi := i.isLt
        let k : Fin N := ⟨i.val,by dsimp [N,m]; omega⟩
        refine ⟨k,?_⟩
        change f k = p.vertices i
        rw [hfP k (by change i.val ≤ p.length; omega)]
        change p.vertices ⟨min i.val p.length,by omega⟩ = p.vertices i
        exact congrArg p.vertices (Fin.ext (min_eq_left (by omega)))
      · let k : Fin N := ⟨N-1-j,by dsimp [N]; omega⟩
        refine ⟨k,?_⟩
        change f k = w j
        rw [hfW k (by change m < N-1-j; dsimp [N]; omega)]
        apply congrArg w
        change N-1-(N-1-j)=j
        dsimp [N]
        omega
  rw [← hsupport]
  exact hhole


/-- Close a path through an external vertex seeing precisely its ends.
This is the length-zero second-path case of the joined-path certificate. -/
theorem closed_path_hole_exact {x y z : V}
    (p : InducedPath G x y) (hp : 2 ≤ p.length)
    (hz : z ∉ p.support)
    (hc : ∀ i ≤ p.length, G.Adj (p.vertexAt i) z ↔ i=0 ∨ i=p.length) :
    IsHoleOfLength G (p.length+2) (insert z p.support) := by
  have hh := joined_paths_hole p (by omega) (fun _ : ℕ => z) 0
    (by intro i hi j hj _; omega)
    (by
      intro i hi j hj
      exact ⟨fun h => False.elim (G.irrefl h),fun h => by omega⟩)
    (by
      intro i hi j hj he
      exact hz (he ▸ p.vertexAt_mem_support i))
    (by
      intro i hi j hj
      rw [hc i hi]
      omega)
    (by omega)
  have he : p.support ∪ {v | ∃ j ≤ (0 : ℕ), (fun _ : ℕ => z) j=v} =
      insert z p.support := by
    ext v
    constructor
    · rintro (hv | ⟨j,hj,hv⟩)
      · exact Or.inr hv
      · exact Or.inl hv.symm
    · rintro (hv | hv)
      · exact Or.inr ⟨0,le_rfl,hv.symm⟩
      · exact Or.inl hv
  rw [he,Nat.add_zero] at hh
  exact hh

end EvenHoleFreeGraphs
