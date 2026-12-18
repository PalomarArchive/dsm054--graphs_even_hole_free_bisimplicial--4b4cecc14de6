module

public import EvenHoleFreeGraphs.Core.PathReversal

/-! Generic indexed-path extensions, subpaths, reversals and connectivity. No wheel geometry is needed. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Extend an indexed induced segment by two external endpoints.
The support of the segment is retained exactly as the new interior.
This is the path analogue of joined_paths_hole, and allows the segment
to be traversed in either orientation. -/
theorem exists_path_of_indexed_interior {x y : V} (hne : x ≠ y)
    (hno : ¬ G.Adj x y) (w : ℕ → V) (d : ℕ)
    (hinj : ∀ i ≤ d, ∀ j ≤ d, w i = w j → i = j)
    (hadj : ∀ i ≤ d, ∀ j ≤ d, G.Adj (w i) (w j) ↔ i+1=j ∨ j+1=i)
    (hdis : ∀ i ≤ d, w i ≠ x ∧ w i ≠ y)
    (hx : ∀ i ≤ d, G.Adj x (w i) ↔ i=0)
    (hy : ∀ i ≤ d, G.Adj y (w i) ↔ i=d) :
    ∃ P : InducedPath G x y, P.length = d+2 ∧
      P.interior = {v | ∃ k ≤ d, w k = v} := by
  classical
  let f : Fin (d+3) → V := fun i =>
    if i.val=0 then x else if i.val=d+2 then y else w (i.val-1)
  have fzero (i : Fin (d+3)) (h : i.val=0) : f i=x := by
    simp only [f]
    exact ite_eq_left h
  have flast (i : Fin (d+3)) (h : i.val=d+2) : f i=y := by
    have h' : i.val≠0 := by omega
    simp only [f]
    rw [ite_eq_right h', ite_eq_left h]
  have fmid (i : Fin (d+3)) (h : 0 < i.val ∧ i.val < d+2) :
      f i=w (i.val-1) := by
    have h₁ : i.val≠0 := by omega
    have h₂ : i.val≠d+2 := by omega
    simp only [f]
    rw [ite_eq_right h₁, ite_eq_right h₂]
  have hf : Function.Injective f := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi0 : i.val=0 <;> by_cases hj0 : j.val=0
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [fzero i hi0] at he
      by_cases hjl : j.val=d+2
      · rw [flast j hjl] at he
        exact False.elim (hne he)
      · rw [fmid j (by omega)] at he
        exact False.elim ((hdis _ (by omega)).1 he.symm)
    · rw [fzero j hj0] at he
      by_cases hil : i.val=d+2
      · rw [flast i hil] at he
        exact False.elim (hne he.symm)
      · rw [fmid i (by omega)] at he
        exact False.elim ((hdis _ (by omega)).1 he)
    · by_cases hil : i.val=d+2 <;> by_cases hjl : j.val=d+2
      · exact Fin.ext (hil.trans hjl.symm)
      · rw [flast i hil,fmid j (by omega)] at he
        exact False.elim ((hdis _ (by omega)).2 he.symm)
      · rw [fmid i (by omega),flast j hjl] at he
        exact False.elim ((hdis _ (by omega)).2 he)
      · rw [fmid i (by omega),fmid j (by omega)] at he
        have he' := hinj _ (by omega) _ (by omega) he
        exact Fin.ext (by omega)
  let P : InducedPath G x y := {
    length := d+2
    vertices := ⟨f,hf⟩
    first := fzero 0 (by simp)
    last := flast (Fin.last (d+2)) rfl
    adj_iff := by
      intro i j
      change G.Adj (f i) (f j) ↔ i.val+1=j.val ∨ j.val+1=i.val
      have hi := i.isLt
      have hj := j.isLt
      by_cases hi0 : i.val=0 <;> by_cases hj0 : j.val=0
      · rw [fzero i hi0,fzero j hj0]
        exact ⟨fun h => False.elim (G.irrefl h),fun h => by omega⟩
      · rw [fzero i hi0]
        by_cases hjl : j.val=d+2
        · rw [flast j hjl]
          exact ⟨fun h => False.elim (hno h),fun h => by omega⟩
        · rw [fmid j (by omega),hx _ (by omega)]
          omega
      · rw [fzero j hj0,G.symm.iff]
        by_cases hil : i.val=d+2
        · rw [flast i hil]
          exact ⟨fun h => False.elim (hno h),fun h => by omega⟩
        · rw [fmid i (by omega),hx _ (by omega)]
          omega
      · by_cases hil : i.val=d+2 <;> by_cases hjl : j.val=d+2
        · rw [flast i hil,flast j hjl]
          exact ⟨fun h => False.elim (G.irrefl h),fun h => by omega⟩
        · rw [flast i hil,fmid j (by omega),hy _ (by omega)]
          omega
        · rw [fmid i (by omega),flast j hjl,G.symm.iff,hy _ (by omega)]
          omega
        · rw [fmid i (by omega),fmid j (by omega),hadj _ (by omega) _ (by omega)]
          omega
  }
  refine ⟨P,rfl,?_⟩
  ext v
  constructor
  · rintro ⟨i,hi,hj,he⟩
    change i.val<d+2 at hj
    change f i=v at he
    exact ⟨i.val-1,by omega,(fmid i ⟨hi,hj⟩).symm.trans he⟩
  · rintro ⟨k,hk,he⟩
    let i : Fin (d+3) := ⟨k+1,by omega⟩
    refine ⟨i,by change 0<k+1; omega,by change k+1<d+2; omega,?_⟩
    change f i=v
    rw [fmid i (by change 0<k+1 ∧ k+1<d+2; omega)]
    change w (k+1-1)=v
    simpa using he

omit [Fintype V] in
/-- Reindex a path along positions `f 0, …, f m` that preserve adjacency
(forward and backward steps alike). The result is an induced path of length `m`
whose support lies in the support of the original path. -/
theorem InducedPath.exists_reindexed_subpath_precise {x y u v : V}
    (P : InducedPath G x y) (m : ℕ) (f : ℕ → ℕ)
    (hbound : ∀ i ≤ m, f i ≤ P.length)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j)
    (hadj : ∀ i ≤ m, ∀ j ≤ m,
      (f i + 1 = f j ∨ f j + 1 = f i) ↔ (i + 1 = j ∨ j + 1 = i))
    (hfirst : P.vertexAt (f 0) = u)
    (hlast : P.vertexAt (f m) = v) :
    ∃ Q : InducedPath G u v, Q.length = m ∧ Q.support ⊆ {z | ∃ i ≤ m, P.vertexAt (f i)=z} := by
  let g : Fin (m+1) → V := fun i => P.vertexAt (f i.val)
  have hg : Function.Injective g := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have hib : i.val ≤ m := by omega
    have hjb : j.val ≤ m := by omega
    have he' : P.vertexAt (f i.val) = P.vertexAt (f j.val) := he
    exact Fin.ext (hinj i.val hib j.val hjb
      (P.vertexAt_inj (hbound i.val hib) (hbound j.val hjb) he'))
  let Q : InducedPath G u v := {
    length := m
    vertices := ⟨g,hg⟩
    first := by
      change P.vertexAt (f ((0 : Fin (m+1)).val)) = u
      rw [Fin.val_zero]
      exact hfirst
    last := by
      change P.vertexAt (f (Fin.last m).val) = v
      exact hlast
    adj_iff := by
      intro i j
      have hi := i.isLt
      have hj := j.isLt
      have hib : i.val ≤ m := by omega
      have hjb : j.val ≤ m := by omega
      change G.Adj (P.vertexAt (f i.val)) (P.vertexAt (f j.val)) ↔
        i.val+1=j.val ∨ j.val+1=i.val
      exact (P.vertexAt_adj_iff (hbound i.val hib) (hbound j.val hjb)).trans
        (hadj i.val hib j.val hjb)
  }
  refine ⟨Q,rfl,?_⟩
  rintro z ⟨i,hi⟩
  have hib : i.val ≤ m := by
    have h := i.isLt
    change i.val < m+1 at h
    omega
  exact ⟨i.val,hib,hi⟩

omit [Fintype V] in
/-- The positive suffix omits the old first vertex, with its support
otherwise contained in the original path. -/
theorem InducedPath.exists_suffix_omitting_start {x y : V}
    (P : InducedPath G x y) (hpos : 1 ≤ P.length) :
    ∃ Q : InducedPath G (P.vertexAt 1) y,
      Q.length = P.length-1 ∧ Q.support ⊆ P.support ∧ x ∉ Q.support := by
  obtain ⟨Q,hlen,hsub⟩ := P.exists_reindexed_subpath_precise
    (P.length-1) (fun i => 1+i)
    (by intro i hi; omega)
    (by intro i hi j hj h; omega)
    (by intro i hi j hj; omega)
    (by rw [Nat.add_zero])
    (by
      have he : 1+(P.length-1)=P.length := by omega
      rw [he,P.vertexAt_last])
  refine ⟨Q,hlen,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,he⟩ := hsub hz
    exact P.mem_support_iff_vertexAt.mpr ⟨1+i,by omega,he⟩
  · intro hx
    obtain ⟨i,hi,he⟩ := hsub hx
    have he' : P.vertexAt (1+i)=P.vertexAt 0 := he.trans P.vertexAt_zero.symm
    have h := P.vertexAt_inj (i := 1+i) (j := 0) (by omega) (by omega) he'
    omega

omit [Fintype V] in
/-- Interior membership expressed in natural-number indices. -/
theorem InducedPath.exists_interior_offset {x y z : V}
    (P : InducedPath G x y) (hz : z ∈ P.interior) :
    ∃ k : ℕ, 0 < k ∧ k < P.length ∧ P.vertexAt k = z := by
  obtain ⟨i,hi,hil,he⟩ := hz
  refine ⟨i.val,hi,hil,?_⟩
  unfold vertexAt
  have he' : (⟨min i.val P.length,by
      have h := min_le_right i.val P.length
      omega⟩ : Fin (P.length+1)) = i :=
    Fin.ext (min_eq_left hil.le)
  rw [he']
  exact he

omit [Fintype V] in
/-- A vertex of the support is an endpoint or an interior vertex. -/
theorem InducedPath.support_endpoint_or_interior {x y z : V}
    (P : InducedPath G x y) (hz : z ∈ P.support) :
    z = x ∨ z = y ∨ z ∈ P.interior := by
  obtain ⟨i,hi⟩ := hz
  have hib := i.isLt
  by_cases h0 : i.val = 0
  · left
    have he : i = 0 := Fin.ext (by rw [Fin.val_zero]; exact h0)
    rw [he,P.first] at hi
    exact hi.symm
  · by_cases hL : i.val = P.length
    · right; left
      have he : i = Fin.last P.length := Fin.ext hL
      rw [he,P.last] at hi
      exact hi.symm
    · exact Or.inr (Or.inr ⟨i,by omega,by omega,hi⟩)

omit [Fintype V] in
/-- Reversal preserves interior containment as well as length. -/
theorem InducedPath.exists_reverse_with_interior {x y : V}
    (P : InducedPath G x y) :
    ∃ Q : InducedPath G y x, Q.length = P.length ∧ Q.interior ⊆ P.interior := by
  exact ⟨P.reverse,rfl,by rw [P.reverse_interior]⟩

omit [Fintype V] in
/-- A path support is connected. -/
theorem InducedPath.support_connected
    {p q : V} (P : InducedPath G p q) : CutConnected G P.support := by
  let f : Fin (P.length+1) → V := fun i => P.vertexAt i.val
  apply cutConnected_indexed_tail (G := G) (d := 0) f (by omega)
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,he⟩ := P.mem_support_iff_vertexAt.mp hx
      exact ⟨⟨i,by omega⟩,Nat.zero_le _,he⟩
    · rintro ⟨i,_,he⟩
      exact P.mem_support_iff_vertexAt.mpr ⟨i.val,by have := i.isLt; omega,he⟩
  · intro i j hij
    exact (P.vertexAt_adj_iff (i := i.val) (j := j.val)
      (by have := i.isLt; omega) (by have := j.isLt; omega)).2 (Or.inl hij)

omit [Fintype V] in
/-- The endpoints of a positive-length induced path are distinct. -/
theorem InducedPath.endpoints_ne_of_pos {a b : V} (P : InducedPath G a b)
    (hp : 0<P.length) : a≠b := by
  intro he
  have h := P.vertexAt_inj (Nat.zero_le _) le_rfl
    (P.vertexAt_zero.trans (he.trans P.vertexAt_last.symm))
  omega

omit [Fintype V] in
/-- A nontrivial induced path has nonadjacent endpoints. -/
theorem InducedPath.endpoints_nonadjacent_of_two_le {a b : V} (P : InducedPath G a b)
    (hp : 2≤P.length) : ¬ G.Adj a b := by
  intro h
  have h' : G.Adj (P.vertexAt 0) (P.vertexAt P.length) := by
    rw [P.vertexAt_zero,P.vertexAt_last]
    exact h
  have he := (P.vertexAt_adj_iff (Nat.zero_le _) le_rfl).1 h'
  omega

omit [Fintype V] in
/-- The only path vertex adjacent to its initial vertex is the
first successor. -/
theorem InducedPath.first_neighbor_of_support {a b t : V} (P : InducedPath G a b)
    (ht : t∈P.support) (hat : G.Adj a t) : t=P.vertexAt 1 := by
  obtain ⟨i,hi,he⟩ := P.mem_support_iff_index.mp ht
  have h : G.Adj (P.vertexAt 0) (P.vertexAt i) := by
    rw [P.vertexAt_zero,he]
    exact hat
  have hc := (P.vertexAt_adj_iff (Nat.zero_le _) hi).1 h
  have hi1 : i=1 := by omega
  exact he.symm.trans (congrArg P.vertexAt hi1)

end EvenHoleFreeGraphs
