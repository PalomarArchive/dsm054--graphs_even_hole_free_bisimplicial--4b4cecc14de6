module

public import EvenHoleFreeGraphs.Hole.HatRim
public import EvenHoleFreeGraphs.Core.ConstructionPaths

/-! A rim closure is an induced arc with precisely the matching
endpoint contacts. It certifies connector parity even when the
connector is a single edge. For nonadjacent endpoints it also
produces an actual induced bypass with the prescribed avoidance. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A certified rim closure between two exterior vertices, avoiding
a prescribed set of rim vertices. Its length includes both contact edges. -/
structure RimRoute {H : Set V} (R : HatRim G H)
    (x y : V) (avoid : Set V) (ε : ℕ) where
  l : ℕ
  r : ℕ
  ordered : l ≤ r
  bounded : r ≤ R.n
  span : r+2 ≤ R.n+l
  rev : Bool
  leftContact : ∀ i, l ≤ i → i ≤ r →
    (G.Adj x (arcVertex (by have := R.hn; omega) R.f i) ↔
      i=(if rev then r else l))
  rightContact : ∀ i, l ≤ i → i ≤ r →
    (G.Adj y (arcVertex (by have := R.hn; omega) R.f i) ↔
      i=(if rev then l else r))
  misses : ∀ i, l ≤ i → i ≤ r →
    arcVertex (by have := R.hn; omega) R.f i ∉ avoid
  parity : (r-l+2)%2=ε

omit [Fintype V] in
/-- The common two-edge closure, with any specified avoidance set.

Common-contact route in (R1), also used to certify a large class.

Manuscript proof: `lem:rim-parity-table`.
-/
theorem HatRim.common_contact_route {H A : Set V} (R : HatRim G H)
    {x y a : V} (ha : a ∈ H) (haA : a ∉ A)
    (hx : G.Adj x a) (hy : G.Adj y a) :
    Nonempty (RimRoute R x y A 0) := by
  have hn := R.hn
  rw [← R.range_eq] at ha
  obtain ⟨i,rfl⟩ := ha
  have he : arcVertex (by omega : 0 < R.n) R.f i.val=R.f i :=
    arcVertex_fin _ R.f i
  refine ⟨⟨i.val,i.val,le_rfl,i.isLt.le,by omega,false,?_,?_,?_,by omega⟩⟩
  · intro j hj hk
    have hj' : j=i.val := by omega
    subst j
    rw [he]
    simp [hx]
  · intro j hj hk
    have hj' : j=i.val := by omega
    subst j
    rw [he]
    simp [hy]
  · intro j hj hk
    have hj' : j=i.val := by omega
    rwa [hj',he]

omit [Fintype V] in
/-- Every connector through the antineighbourhood has opposite parity
to a certified rim route, including the triangle boundary case.

Residual-only route parity, including the triangle boundary.

Manuscript proof: `lem:rim-parity-table`.
-/
theorem RimRoute.connector_parity {H A : Set V} {R : HatRim G H}
    {x y : V} {ε : ℕ} (C : RimRoute R x y A ε)
    (hG : EvenHoleFree G) (hx : x ∉ H) (hy : y ∉ H)
    (P : InducedPath G x y) (hp : 1 ≤ P.length)
    (hP : P.interior ⊆ antineighborhood G H) :
    P.length%2≠ε := by
  have h := connector_arc_odd hG P hp hx hy hP R.hn R.f R.range_eq R.adj_iff
    C.ordered C.bounded C.span C.rev C.leftContact C.rightContact
  have he := C.parity
  omega

omit [Fintype V] in
/-- A route of odd length excludes an edge between its endpoints. -/
theorem RimRoute.nonadjacent_of_odd {H A : Set V} {R : HatRim G H}
    {x y : V} (C : RimRoute R x y A 1)
    (hG : EvenHoleFree G) (hx : x ∉ H) (hy : y ∉ H) : ¬ G.Adj x y := by
  intro hxy
  let w (i : ℕ) := if i=0 then x else y
  obtain ⟨P,hPL,_⟩ := exists_indexed_path_exact (G := G) (x := x) (y := y) 1 w
    (by simp [w]) (by simp [w])
    (by
      intro i hi j hj he
      interval_cases i <;> interval_cases j <;> simp_all [w,hxy.ne])
    (by
      intro i hi j hj
      interval_cases i <;> interval_cases j <;> simp [w,hxy,hxy.symm])
  have hP : P.interior ⊆ antineighborhood G H := by
    intro z hz
    obtain ⟨i,hi,hil,_⟩ := P.exists_interior_offset hz
    omega
  exact C.connector_parity hG hx hy P (by omega) hP (by omega)

omit [Fintype V] in
/-- For nonadjacent endpoints the route is an actual induced path,
with all interior vertices on the rim and outside the avoided set. -/
theorem RimRoute.exists_bypass {H A : Set V} {R : HatRim G H}
    {x y : V} {ε : ℕ} (C : RimRoute R x y A ε)
    (hx : x ∉ H) (hy : y ∉ H) (hne : x≠y) (hno : ¬ G.Adj x y) :
    ∃ P : InducedPath G x y, P.length=C.r-C.l+2 ∧
      P.interior ⊆ H\A ∧ P.length%2=ε := by
  have hn := R.hn
  obtain ⟨a,b,Q,hQL,hQS,hxQ,hyQ⟩ :=
    exists_contacted_arc_path R.hn R.f R.adj_iff C.ordered C.bounded
      C.span C.rev C.leftContact C.rightContact
  have hQH (i : ℕ) : Q.vertexAt i ∈ H := by
    apply holeArc_subset (by omega : 0<R.n) R.f R.range_eq C.l C.r
    rw [← hQS]
    exact Q.vertexAt_mem_support i
  obtain ⟨P,hPL,hPI⟩ := exists_path_of_indexed_interior hne hno Q.vertexAt Q.length
    (fun i hi j hj h => Q.vertexAt_inj hi hj h)
    (fun i hi j hj => Q.vertexAt_adj_iff hi hj)
    (fun i _ => ⟨fun he => hx (he ▸ hQH i),fun he => hy (he ▸ hQH i)⟩)
    hxQ hyQ
  have hset : {v | ∃ i ≤ Q.length, Q.vertexAt i=v} = Q.support := by
    ext v
    exact Q.mem_support_iff_index.symm
  rw [hset,hQS] at hPI
  have hlen : P.length=C.r-C.l+2 := by omega
  refine ⟨P,hlen,?_,?_⟩
  · intro z hz
    rw [hPI] at hz
    obtain ⟨i,hi,hj,rfl⟩ := hz
    exact ⟨R.mem_of_range ⟨arcIndex _ i,rfl⟩,C.misses i hi hj⟩
  · rw [hlen]
    exact C.parity

omit [Fintype V] in
/-- The two hat–leaf closures have equal parity, and one can avoid
any specified different leaf base. -/
theorem HatRim.hat_leaf_route {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {y x : V} (hy : y ∈ originalY G H) {k : Fin R.n}
    (hx : LeafAt G H x (R.f k))
    (A : Set V) (havoid : ∀ a ∈ A, ∃ j : Fin R.n, R.f j=a ∧
      2 ≤ j.val ∧ j.val≠k.val)
    (hside : (∀ a ∈ A, ∀ j : Fin R.n, R.f j=a → k.val < j.val) ∨
      (∀ a ∈ A, ∀ j : Fin R.n, R.f j=a → j.val < k.val)) :
    Nonempty (RimRoute R y x A ((k.val+1)%2)) := by
  have hn := R.hn
  have hk := R.leaf_index_ge_two c hx
  have hkl := k.isLt
  have hnodd := hole_length_mod_two hG
    (show IsHoleOfLength G R.n H from ⟨R.hn,R.f,R.range_eq,R.adj_iff⟩)
  have hhat (i : ℕ) (hi : i ≤ R.n) :
      G.Adj y (arcVertex (by omega : 0 < R.n) R.f i) ↔
        i=0 ∨ i=1 ∨ i=R.n := by
    change G.Adj y (R.f (arcIndex _ i)) ↔ _
    rw [normalized_hat_contact R.hn R.f R.range_eq c R.hat hy,arcIndex_val]
    split <;> omega
  have hleaf (i : ℕ) (hi : i ≤ R.n) :
      G.Adj x (arcVertex (by omega : 0 < R.n) R.f i) ↔ i=k.val := by
    have hm : arcVertex (by omega : 0 < R.n) R.f i ∈ H := by
      have hr : arcVertex (by omega : 0 < R.n) R.f i ∈ Set.range R.f :=
        ⟨arcIndex _ i,rfl⟩
      rwa [R.range_eq] at hr
    rw [hx.2.2 _ hm]
    change R.f (arcIndex _ i)=R.f k ↔ _
    constructor
    · intro he
      have hv := congrArg Fin.val (R.f.injective he)
      rw [arcIndex_val] at hv
      split at hv <;> omega
    · intro he
      apply congrArg R.f
      apply Fin.ext
      rw [arcIndex_val,ite_eq_left (by omega)]
      exact he
  have hmiss (i : ℕ) (hi : i ≤ R.n)
      (h : arcVertex (by omega : 0 < R.n) R.f i ∈ A) :
      i < R.n ∧ i≠k.val := by
    obtain ⟨j,hj,hj2,hjne⟩ := havoid _ h
    have he := congrArg Fin.val (R.f.injective hj)
    change j.val=(arcIndex _ i).val at he
    rw [arcIndex_val] at he
    split at he <;> omega
  rcases hside with hside|hside
  · refine ⟨⟨1,k.val,by omega,by omega,by omega,false,?_,?_,?_,by omega⟩⟩
    · intro i hi hil
      rw [hhat i (by omega)]
      simp ; omega
    · intro i hi hil
      simpa using hleaf i (by omega)
    · intro i hi hil ha
      have hdata := hmiss i (by omega) ha
      let j : Fin R.n := ⟨i,hdata.1⟩
      have hj : R.f j=arcVertex (by omega : 0 < R.n) R.f i :=
        (arcVertex_fin _ R.f j).symm
      have h := hside _ ha j hj
      change k.val < i at h
      omega
  · refine ⟨⟨k.val,R.n,by omega,le_rfl,by omega,true,?_,?_,?_,by omega⟩⟩
    · intro i hi hil
      rw [hhat i hil]
      simp ; omega
    · intro i hi hil
      simpa using hleaf i hil
    · intro i hi hil ha
      have hdata := hmiss i hil ha
      let j : Fin R.n := ⟨i,hdata.1⟩
      have hj : R.f j=arcVertex (by omega : 0 < R.n) R.f i :=
        (arcVertex_fin _ R.f j).symm
      have h := hside _ ha j hj
      change i < k.val at h
      omega

end EvenHoleFreeGraphs
