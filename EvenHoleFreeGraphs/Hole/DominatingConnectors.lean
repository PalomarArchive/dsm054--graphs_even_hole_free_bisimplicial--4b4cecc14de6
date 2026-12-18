module

public import EvenHoleFreeGraphs.Hole.RimReplacement
public import EvenHoleFreeGraphs.Hole.HatNormalization
public import EvenHoleFreeGraphs.Connectors.ConnectorParity
public import EvenHoleFreeGraphs.Core.JoinedPathCertificate

/-! Exact replacement holes and domination by a farthest-leaf connector. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A hat-to-leaf induced connector through M, together with
the arc from index one to the leaf base, forms an induced hole
with exactly the stated vertex set. -/
theorem hat_leaf_replacement_hole {H : Set V} {n : ℕ}
    (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f = H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    (k : Fin n) (hk : 2 ≤ k.val) {y x : V}
    (hyH : y ∉ H) (hy : ∀ i : Fin n, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1)
    (hx : LeafAt G H x (f k)) (p : InducedPath G y x)
    (hp : p.interior ⊆ antineighborhood G H) :
    IsHole G (p.support ∪ holeInterval f 1 k.val) := by
  classical
  have hklt := k.isLt
  have hneq : y ≠ x := by
    intro he
    have h := (hy k).1 (he.symm ▸ (hx.2.2 _ hx.2.1).2 rfl)
    omega
  have hpos : 1 ≤ p.length := by
    by_contra h
    have h0 : p.length=0 := by omega
    exact hneq (p.vertexAt_zero.symm.trans (h0 ▸ p.vertexAt_last))
  have hw (i : ℕ) (hi : i ≤ k.val) :
      arcVertex (by omega : 0<n) f i = f ⟨i,by omega⟩ :=
    arcVertex_fin _ f ⟨i,by omega⟩
  have hyw (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ k.val) :
      G.Adj y (arcVertex (by omega : 0<n) f i) ↔ i=1 := by
    rw [hw i hj,hy]
    change (i=0 ∨ i=1) ↔ i=1
    omega
  have hxw (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ k.val) :
      G.Adj x (arcVertex (by omega : 0<n) f i) ↔ i=k.val := by
    let t : Fin n := ⟨i,by omega⟩
    have ht : f t ∈ H := by rw [← hf]; exact ⟨t,rfl⟩
    change G.Adj x (arcVertex (by omega : 0<n) f t.val) ↔ _
    rw [arcVertex_fin,hx.2.2 _ ht]
    constructor
    · intro he
      exact congrArg Fin.val (f.injective he)
    · intro he
      exact congrArg f (Fin.ext he)
  have hh := connector_arc_hole_exact p hpos hyH hx.1 hp hn f hf ha
    (l:=1) (r:=k.val) (by omega) (by omega) (by omega) false
    hyw hxw (by omega)
  rw [← holeInterval_eq_arc (by omega : 0<n) f hklt] at hh
  exact ⟨_,hh⟩

/-- In a counterexample, every hat-to-leaf connector whose leaf
base is farthest along the normalized long arc dominates M.
The hole is replaced by the connector together with that arc.
This uses exactly the smaller-graph hole conclusion.

Manuscript proof: `lem:hat-leaf`.
-/
theorem farthest_leaf_connector_dominates {H : Set V} {n : ℕ}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (claims : AttachmentGeometry G H)
    (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f = H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    (hhat : TwoBase G H (f ⟨0,by omega⟩) (f ⟨1,by omega⟩))
    (k : Fin n) (hk : 2 ≤ k.val)
    (hmax : ∀ j : Fin n, (∃ v, LeafAt G H v (f j)) →
      1 ≤ j.val ∧ j.val ≤ k.val)
    {y x : V} (hy : y ∈ originalY G H) (hx : LeafAt G H x (f k))
    (p : InducedPath G y x) (hp : p.interior ⊆ antineighborhood G H) :
    Disjoint (antineighborhood G H) (antineighborhood G p.support) := by
  classical
  let A := holeInterval f 1 k.val
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  have hmem (i : Fin n) : f i ∈ H := by rw [← hf]; exact ⟨i,rfl⟩
  have hyH : y ∉ H := by
    obtain ⟨a,b,h⟩ := hy
    exact h.1
  have hA : A ⊆ H := holeInterval_subset f hf _ _
  have hoA : f o ∈ A := ⟨o,le_rfl,show 1 ≤ k.val by omega,rfl⟩
  have hkA : f k ∈ A := ⟨k,by omega,le_rfl,rfl⟩
  have hproper : ∃ v ∈ H, v ∉ A := by
    refine ⟨f z,hmem z,?_⟩
    rintro ⟨i,hi,hil,he⟩
    have h := congrArg Fin.val (f.injective he)
    change i.val=0 at h
    omega
  have hT : IsHole G (p.support ∪ A) :=
    hat_leaf_replacement_hole hn f hf ha k hk hyH
      (normalized_hat_contact hn f hf claims hhat hy) hx p hp
  have hTS : p.support ∪ A ⊆ Hᶜ ∪ A := by
    intro v hv
    rcases hv with h | h
    · obtain ⟨i,hi,rfl⟩ := p.mem_support_iff_vertexAt.1 h
      exact Or.inl (connector_vertex_outside p hyH hx.1 hp i hi)
    · exact Or.inr h
  have hcover : ∀ v ∈ attachments G H, HasContact G v A := by
    intro v hv
    rcases claims.classification hv with (h | h) | h
    · obtain ⟨a,hvleaf⟩ := h
      have haH := hvleaf.2.1
      rw [← hf] at haH
      obtain ⟨j,rfl⟩ := haH
      have hj := hmax j ⟨v,hvleaf⟩
      exact ⟨f j,⟨j,hj.1,hj.2,rfl⟩,(hvleaf.2.2 _ (hmem j)).2 rfl⟩
    · exact ⟨f o,hoA,(normalized_hat_contact hn f hf claims hhat h o).2 (Or.inr rfl)⟩
    · exact ⟨f k,hkA,claims.oneBase_sees_large (f k) ⟨x,Or.inl hx⟩ v h⟩
  have hd := replacement_hole_dominates hG hsmall hbad hA hproper hT
    (fun _ h => Or.inr h) hTS hcover
  apply Set.disjoint_left.mpr
  intro m hm hmp
  apply Set.disjoint_left.mp hd hm
  refine ⟨?_,?_⟩
  · rintro (h | h)
    · exact hmp.1 h
    · exact hm.1 (hA h)
  · intro v hv
    rcases hv with h | h
    · exact hmp.2 v h
    · exact hm.2 v (hA h)

end EvenHoleFreeGraphs
