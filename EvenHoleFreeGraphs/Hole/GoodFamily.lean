module

public import EvenHoleFreeGraphs.Hole.Completion
public import EvenHoleFreeGraphs.Core.NeighborhoodMap

/-! The completed graph is smaller, its protected residual is
exactly M, and the good family F is nonempty by smaller-order induction. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u v
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Replace the two markers by the two endpoints of the hat edge.
The third rim vertex is omitted, certifying strict decrease. -/
theorem HatRim.completed_card_lt {H : Set V} (R : HatRim G H)
    [Fintype (Hᶜ : Set V)] :
    Fintype.card ((Hᶜ : Set V) ⊕ Bool) < Fintype.card V := by
  have hn := R.hn
  let i : Bool → Fin R.n := fun b => if b then ⟨1,by omega⟩ else ⟨0,by omega⟩
  let e : (Hᶜ : Set V) ⊕ Bool → V :=
    Sum.elim Subtype.val (fun b => R.f (i b))
  have hmem (b : Bool) : R.f (i b) ∈ H := by
    exact R.mem_of_range ⟨i b,rfl⟩
  apply Fintype.card_lt_of_injective_not_surjective e
  · intro x y he
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext he)
    · have h' : (x:V) = R.f (i y) := he
      exact False.elim (x.property (by rw [h']; exact hmem y))
    · have h' : (y:V) = R.f (i x) := he.symm
      exact False.elim (y.property (by rw [h']; exact hmem x))
    · apply congrArg Sum.inr
      have h := congrArg Fin.val (R.f.injective he)
      cases x <;> cases y <;> simp_all [i]
  · intro hs
    let t : Fin R.n := ⟨2,by omega⟩
    have htH : R.f t ∈ H := R.mem_of_range ⟨t,rfl⟩
    obtain ⟨x,hx⟩ := hs (R.f t)
    rcases x with x|x
    · have h' : (x:V) = R.f t := hx
      exact x.property (by rw [h']; exact htH)
    · have h := congrArg Fin.val (R.f.injective hx)
      cases x <;> simp [i,t] at h

/-- The two marker vertices of the completed graph, as a set. -/
def completedMarkerPair (S : Set V) : Set (S ⊕ Bool) :=
  {Sum.inr false, Sum.inr true}

/-- The two markers form a clique of size at most two in the completed graph. -/
theorem HatRim.completedMarkerPair_clique {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] :
    (R.completedGraph hG D).IsClique (completedMarkerPair Hᶜ) ∧
      (completedMarkerPair Hᶜ).ncard ≤ 2 := by
  classical
  constructor
  · intro x hx y hy hne
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact False.elim (hne (hx.trans hy.symm))
    · rw [hx,hy]
      change (⊤ : SimpleGraph Bool).Adj false true
      decide
    · rw [hx,hy]
      change (⊤ : SimpleGraph Bool).Adj true false
      decide
    · exact False.elim (hne (hx.trans hy.symm))
  · unfold completedMarkerPair
    rw [Set.ncard_pair (by
      intro h
      have h' := Sum.inr.inj h
      cases h')]

/-- A vertex of M is neither a marker neighbour nor a marker. -/
theorem HatRim.completed_residual_old_iff {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] (x : (Hᶜ : Set V)) :
    Sum.inl x ∈ antineighborhood (R.completedGraph hG D) (completedMarkerPair Hᶜ) ↔
      (x:V) ∈ antineighborhood G H := by
  constructor
  · intro hx
    have h0 : x ∉ R.markerNeighbors false := fun h =>
      hx.2 (Sum.inr false) (Or.inl rfl) h
    have h1 : x ∉ R.markerNeighbors true := fun h =>
      hx.2 (Sum.inr true) (Or.inr rfl) h
    rcases R.exterior_cases D.claims x with hm|hy|hp|hq|hk
    · exact hm
    · exact False.elim (h0 (Or.inl (Or.inl hy)))
    · exact False.elim (h0 (Or.inl (Or.inr hp)))
    · exact False.elim (h1 (Or.inl hq))
    · exact False.elim (h0 (Or.inr hk))
  · intro hm
    have hnoX : (x:V) ∉ originalX G H := by
      intro hx
      obtain ⟨a,ha,hxa⟩ := (originalX_attachment hx).2
      exact hm.2 a ha hxa
    have hnoY : (x:V) ∉ originalY G H :=
      fun h => Set.disjoint_left.mp originalY_disjoint hm h
    have hnoK : (x:V) ∉ originalK G H :=
      fun h => Set.disjoint_left.mp originalK_disjoint hm h
    refine ⟨by simp [completedMarkerPair],?_⟩
    intro z hz
    rcases hz with he|he
    · rw [he]
      change x ∉ R.markerNeighbors false
      rintro ((h|h)|h)
      · exact hnoY h
      · exact hnoX (R.leafClass_subset_X 0 h)
      · exact hnoK h
    · rw [he]
      change x ∉ R.markerNeighbors true
      rintro (h|h)
      · exact hnoX (R.leafClass_subset_X 1 h)
      · exact hnoK h

/-- The good family: antineighbours `m` of `H` whose vertex is bisimplicial in the completed graph. -/
def HatRim.goodFamily {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] : Set V :=
  {m | ∃ hm : m ∈ antineighborhood G H,
    Bisimplicial (R.completedGraph hG D) (Sum.inl ⟨m,hm.1⟩)}

/-- The good family is nonempty when the antineighbourhood of `H` is nonempty. -/
theorem HatRim.goodFamily_nonempty {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (D : HoleCounterexampleData G H)
    (hnd : (antineighborhood G H).Nonempty)
    [Fintype (Hᶜ : Set V)] : (R.goodFamily hG D).Nonempty := by
  let J := R.completedGraph hG D
  have hQ := R.completedMarkerPair_clique hG D
  obtain ⟨m,hm⟩ := hnd
  have hres : (antineighborhood J (completedMarkerPair Hᶜ)).Nonempty :=
    ⟨Sum.inl ⟨m,hm.1⟩,(R.completed_residual_old_iff hG D ⟨m,hm.1⟩).2 hm⟩
  obtain ⟨w,hw,hgood⟩ :=
    (hsmall _ J R.completed_card_lt (R.completedGraph_evenHoleFree hG D)).2
      (completedMarkerPair Hᶜ) hQ.1 hQ.2 hres
  rcases w with x|b
  · have hx := (R.completed_residual_old_iff hG D x).1 hw
    exact ⟨(x:V),hx,hgood⟩
  · cases b
    · exact False.elim (hw.1 (Or.inl rfl))
    · exact False.elim (hw.1 (Or.inr rfl))

end EvenHoleFreeGraphs
