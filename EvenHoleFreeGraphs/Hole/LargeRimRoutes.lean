module

public import EvenHoleFreeGraphs.Hole.RimRoutes
public import EvenHoleFreeGraphs.Connectors.ContactParity

/-! The sector containing the common hat edge determines the parity
of a large attachment. The two routes have the same parity, and one
avoids every leaf base. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The hole vertices that are leaf bases. -/
def leafBases (G : SimpleGraph V) (H : Set V) : Set V :=
  {h | ∃ x, LeafAt G H x h}

/-- The two extreme contacts on the complementary rim path. The
third contact ensures that the complementary sector is induced. -/
structure LargeRimSector {H : Set V} (R : HatRim G H) (b : V) where
  first : Fin R.n
  last : Fin R.n
  first_ge : 2 ≤ first.val
  gap : first.val+2 ≤ last.val
  first_contact : G.Adj b (R.f first)
  last_contact : G.Adj b (R.f last)
  bounds : ∀ i : Fin R.n, G.Adj b (R.f i) →
    first.val ≤ i.val ∧ i.val ≤ last.val

/-- Extremal contacts exist when a large attachment misses the hat
edge. They cannot be consecutive because there is a third contact. -/
theorem HatRim.exists_large_sector {H : Set V} (R : HatRim G H)
    {b : V} (hb : b ∈ originalK G H)
    (h0 : ¬ G.Adj b (R.f ⟨0,by have := R.hn; omega⟩))
    (h1 : ¬ G.Adj b (R.f ⟨1,by have := R.hn; omega⟩)) :
    Nonempty (LargeRimSector R b) := by
  classical
  let s := Finset.univ.filter (fun i : Fin R.n => G.Adj b (R.f i))
  have hs : s.Nonempty := by
    obtain ⟨_,h,hh,hbh⟩ := originalK_attachment hb
    rw [← R.range_eq] at hh
    obtain ⟨i,rfl⟩ := hh
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbh⟩⟩
  let i := s.min' hs
  let j := s.max' hs
  have hi : i ∈ s := Finset.min'_mem s hs
  have hj : j ∈ s := Finset.max'_mem s hs
  have hbi : G.Adj b (R.f i) := (Finset.mem_filter.mp hi).2
  have hbj : G.Adj b (R.f j) := (Finset.mem_filter.mp hj).2
  have hbounds (t : Fin R.n) (ht : G.Adj b (R.f t)) :
      i.val ≤ t.val ∧ t.val ≤ j.val := by
    have ht' : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    exact ⟨Finset.min'_le s t ht',Finset.le_max' s t ht'⟩
  have hi2 : 2 ≤ i.val := by
    by_contra hn
    have hc : i.val=0 ∨ i.val=1 := by omega
    rcases hc with h|h
    · exact h0 ((show i=⟨0,by have := R.hn; omega⟩ from Fin.ext h) ▸ hbi)
    · exact h1 ((show i=⟨1,by have := R.hn; omega⟩ from Fin.ext h) ▸ hbi)
  have hgap : i.val+2 ≤ j.val := by
    by_contra hn
    have hsub : supportIn G H b ⊆ ({R.f i,R.f j} : Set V) := by
      intro x hx
      have hxH := hx.2
      rw [← R.range_eq] at hxH
      obtain ⟨t,rfl⟩ := hxH
      have ht := hbounds t hx.1
      have he : t.val=i.val ∨ t.val=j.val := by omega
      exact he.elim (fun h => Or.inl (congrArg R.f (Fin.ext h)))
        (fun h => Or.inr (congrArg R.f (Fin.ext h)))
    -- Keep the cardinality inequalities numeric. Simplifying the
    -- entire hypothesis in the singleton case can turn it into
    -- a structural assertion about the support instead.
    have hcard : (supportIn G H b).ncard ≤ ({R.f i,R.f j} : Set V).ncard :=
      Set.ncard_le_ncard hsub
    have hpair : ({R.f i,R.f j} : Set V).ncard ≤ 2 := by
      by_cases he : R.f i=R.f j
      · simp [he]
      · rw [Set.ncard_pair he]
    exact (by decide : ¬ (3 : ℕ) ≤ 2)
      ((originalK_card hb).trans (hcard.trans hpair))
  exact ⟨⟨i,j,hi2,hgap,hbi,hbj,hbounds⟩⟩

omit [Fintype V] in
/-- Rotate to the last contact. The gap through the hat edge
contains no intermediate contact and hence has odd length. -/
theorem LargeRimSector.odd_gap {H : Set V} {R : HatRim G H}
    {b : V} (S : LargeRimSector R b) (hG : EvenHoleFree G)
    (hb : b ∉ H) : (R.n+S.first.val-S.last.val)%2=1 := by
  have hn := R.hn
  have hi := S.first.isLt
  have hj := S.last.isLt
  have hgap := S.gap
  let g := rotateEmbedding R.f S.last
  let d := R.n+S.first.val-S.last.val
  let z : Fin R.n := ⟨0,by omega⟩
  let t : Fin R.n := ⟨d,by dsimp [d]; omega⟩
  have hga (i j : Fin R.n) : G.Adj (g i) (g j) ↔
      (SimpleGraph.cycleGraph R.n).Adj i j :=
    (R.adj_iff _ _).trans (rotateIndex_adj hn S.last i j)
  have hg0 : g z=R.f S.last := by
    change R.f (rotateIndex S.last z)=R.f S.last
    rw [show z=⟨0,by omega⟩ from rfl,rotateIndex_zero]
  have hgt : g t=R.f S.first := by
    apply congrArg R.f
    apply Fin.ext
    change (if S.last.val+d < R.n then S.last.val+d else S.last.val+d-R.n)=S.first.val
    dsimp [d]
    split <;> omega
  have hno (q : Fin R.n) (hq0 : 0 < q.val) (hqt : q.val < d) :
      ¬ G.Adj b (g q) := by
    intro hc
    have h := S.bounds (rotateIndex S.last q) hc
    change S.first.val ≤
      (if S.last.val+q.val < R.n then S.last.val+q.val else S.last.val+q.val-R.n) ∧
      (if S.last.val+q.val < R.n then S.last.val+q.val else S.last.val+q.val-R.n)
        ≤ S.last.val at h
    dsimp [d] at hqt
    by_cases he : S.last.val+q.val < R.n <;> simp [he] at h <;> omega
  have hb' : b ∉ Set.range g := by
    rw [show Set.range g=H from (rotateEmbedding_range R.f S.last).trans R.range_eq]
    exact hb
  have h := contact_interval_odd hn hG g hga hb' z t
    (by change 0 < d; dsimp [d]; omega)
    (by change d+1 < R.n+0; dsimp [d]; omega)
    (by rw [hg0]; exact S.last_contact)
    (by rw [hgt]; exact S.first_contact)
    (fun q hq hqt => hno q hq hqt)
  change (d-0)%2=1 at h
  simpa [d] using h

omit [Fintype V] in
/-- Common endpoint contacts give a two-edge route. The endpoint
cannot be a leaf base. -/
theorem HatRim.hat_large_common_route {H : Set V} (R : HatRim G H)
    (c : AttachmentGeometry G H) {y b : V} (hy : y ∈ originalY G H)
    (i : Fin R.n) (hi : i.val ≤ 1) (hb : G.Adj b (R.f i)) :
    Nonempty (RimRoute R y b (leafBases G H) 0) := by
  have hbase : R.f i ∉ leafBases G H := by
    rintro ⟨x,hx⟩
    have := R.leaf_index_ge_two c hx
    omega
  have hmem : R.f i ∈ H := by
    have h : R.f i ∈ Set.range R.f := ⟨i,rfl⟩
    rwa [R.range_eq] at h
  have hyi : G.Adj y (R.f i) := by
    rw [normalized_hat_contact R.hn R.f R.range_eq c R.hat hy]
    omega
  exact R.common_contact_route hmem hbase hyi hb

/-- If the attachment misses the hat edge, the two routes through
the sector have the same parity. One avoids every leaf base. -/
theorem LargeRimSector.hat_route {H : Set V} {R : HatRim G H}
    {b y : V} (S : LargeRimSector R b)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    (hb : b ∈ originalK G H) (hy : y ∈ originalY G H) :
    Nonempty (RimRoute R y b (leafBases G H) ((S.first.val+1)%2)) := by
  have hn := R.hn
  have hi := S.first.isLt
  have hj := S.last.isLt
  have hi2 := S.first_ge
  have hgap := S.gap
  have hbH := (originalK_attachment hb).1
  have hodd := S.odd_gap hG hbH
  have hnodd := hole_length_mod_two hG
    (show IsHoleOfLength G R.n H from ⟨R.hn,R.f,R.range_eq,R.adj_iff⟩)
  have hhat (i : ℕ) (hi : i ≤ R.n) :
      G.Adj y (arcVertex (by omega : 0 < R.n) R.f i) ↔
        i=0 ∨ i=1 ∨ i=R.n := by
    change G.Adj y (R.f (arcIndex _ i)) ↔ _
    rw [normalized_hat_contact R.hn R.f R.range_eq c R.hat hy,arcIndex_val]
    split <;> omega
  have hfirst (i : ℕ) (hi : 1 ≤ i) (hil : i ≤ S.first.val) :
      G.Adj b (arcVertex (by omega : 0 < R.n) R.f i) ↔ i=S.first.val := by
    let t : Fin R.n := ⟨i,by omega⟩
    change G.Adj b (arcVertex _ R.f t.val) ↔ _
    rw [arcVertex_fin]
    constructor
    · intro hc
      have h := (S.bounds t hc).1
      change S.first.val ≤ i at h
      omega
    · intro he
      have ht : t=S.first := Fin.ext he
      rw [ht]
      exact S.first_contact
  have hlast (i : ℕ) (hi : S.last.val ≤ i) (hil : i ≤ R.n) :
      G.Adj b (arcVertex (by omega : 0 < R.n) R.f i) ↔ i=S.last.val := by
    change G.Adj b (R.f (arcIndex _ i)) ↔ _
    constructor
    · intro hc
      have h := S.bounds (arcIndex _ i) hc
      rw [arcIndex_val] at h
      split at h <;> omega
    · intro he
      rw [show arcIndex (by omega : 0 < R.n) i=S.last from
        Fin.ext (by rw [arcIndex_val,ite_eq_left (by omega)]; exact he)]
      exact S.last_contact
  have hbase (i : ℕ) (hil : i ≤ R.n)
      (h : arcVertex (by omega : 0 < R.n) R.f i ∈ leafBases G H) :
      S.first.val ≤ i ∧ i ≤ S.last.val := by
    obtain ⟨x,hx⟩ := h
    have hc := c.oneBase_sees_large _ ⟨x,Or.inl hx⟩ b hb
    have he := S.bounds (arcIndex (by omega : 0 < R.n) i) hc
    rw [arcIndex_val] at he
    split at he <;> omega
  have hnotboth : ¬ (R.f S.first ∈ leafBases G H ∧ R.f S.last ∈ leafBases G H) := by
    rintro ⟨⟨x,hx⟩,⟨z,hz⟩⟩
    have hne : S.first≠S.last := fun h => by
      have he := congrArg Fin.val h
      omega
    have h := R.leaf_indices_adjacent c hx hz hne
    omega
  by_cases hF : R.f S.first ∈ leafBases G H
  · have hL : R.f S.last ∉ leafBases G H := fun h => hnotboth ⟨hF,h⟩
    refine ⟨⟨S.last.val,R.n,by omega,le_rfl,by omega,true,?_,?_,?_,by omega⟩⟩
    · intro i hi hil
      rw [hhat i hil]
      simp ; omega
    · intro i hi hil
      simpa using hlast i hi hil
    · intro i hi hil h
      have h' := hbase i hil h
      have he : i=S.last.val := by omega
      rw [he,arcVertex_fin] at h
      exact hL h
  · refine ⟨⟨1,S.first.val,by omega,by omega,by omega,false,?_,?_,?_,by omega⟩⟩
    · intro i hi hil
      rw [hhat i (by omega)]
      simp ; omega
    · intro i hi hil
      simpa using hfirst i hi hil
    · intro i hi hil h
      have h' := hbase i (by omega) h
      have he : i=S.first.val := by omega
      rw [he,arcVertex_fin] at h
      exact hF h

/-- For each large attachment the same route parity works for all hats,
with the route avoiding every leaf base. -/
theorem HatRim.large_route_family {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {b : V} (hb : b ∈ originalK G H) :
    ∃ ε : ℕ, ε ≤ 1 ∧ ∀ y ∈ originalY G H,
      Nonempty (RimRoute R y b (leafBases G H) ε) := by
  classical
  let z : Fin R.n := ⟨0,by have := R.hn; omega⟩
  let o : Fin R.n := ⟨1,by have := R.hn; omega⟩
  by_cases h0 : G.Adj b (R.f z)
  · exact ⟨0,by omega,fun y hy => R.hat_large_common_route c hy z (by change 0 ≤ 1; omega) h0⟩
  by_cases h1 : G.Adj b (R.f o)
  · exact ⟨0,by omega,fun y hy => R.hat_large_common_route c hy o (by change 1 ≤ 1; omega) h1⟩
  obtain ⟨S⟩ := R.exists_large_sector hb h0 h1
  exact ⟨(S.first.val+1)%2,by omega,fun y hy => S.hat_route hG c hb hy⟩

end EvenHoleFreeGraphs
