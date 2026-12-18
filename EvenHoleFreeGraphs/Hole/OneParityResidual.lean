module

public import EvenHoleFreeGraphs.Hole.MinimumHatPivot
public import EvenHoleFreeGraphs.Core.FirstTargetPath

/-! The one-parity residual, on the original vertex set.
The component certificate is deliberately independent of the
representation of the two markers. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Residual vertices outside `H` that miss both pivots `y` and `k`. -/
def pivotResidual (G : SimpleGraph V) (H : Set V) (y k : V) : Set V :=
  {m | m ∈ antineighborhood G H ∧ ¬ G.Adj m y ∧ ¬ G.Adj m k}

/-- Leaf-class vertices that miss both pivots `y` and `k`. -/
def HatRim.pivotLeaves {H : Set V} (R : HatRim G H) (y k : V) (ε : ℕ) : Set V :=
  {x | x ∈ R.leafClass ε ∧ ¬ G.Adj x y ∧ ¬ G.Adj x k}

/-- A candidate component of the completed residual, expressed
entirely on original vertices. All its incidences are original.
Closure is required only within the residual's three classes.
No leaf-existence assertion or smaller-graph induction is needed
for the local component certificate. -/
structure PivotResidualComponent {H : Set V} (R : HatRim G H)
    (f y k : V) (C : Set V) : Prop where
  subset : C ⊆ pivotResidual G H y k ∪ R.pivotLeaves y k 0 ∪ R.pivotLeaves y k 1
  connected : CutConnected G C
  contact : HasContact G f C
  closed : ∀ u ∈ C, ∀ v ∈ pivotResidual G H y k ∪ R.pivotLeaves y k 0 ∪ R.pivotLeaves y k 1,
    G.Adj u v → v ∈ C
  pivotNeighbors : ∀ m ∈ pivotResidual G H y k, G.Adj f m → m ∈ C

/-- A leaf in the even class missing both selected attachments
has all its original residual neighbours in the selected residual.

Manuscript statement: `lem:one-parity`.
-/
theorem HatRim.even_leaf_support_residual {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {y k x : V} (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hx : x ∈ R.pivotLeaves y k 0) :
    supportIn G (antineighborhood G H) x ⊆ pivotResidual G H y k := by
  intro m hm
  have hxX := R.leafClass_subset_X 0 hx.1
  have hne : y≠x := fun he => originalX_not_Y hxX (he ▸ hy)
  refine ⟨hm.2,?_,?_⟩
  · intro hmy
    obtain ⟨P,hPL,hPI⟩ := exists_two_edge_path hmy.symm hm.1.symm hne
      (fun h => hx.2.1 h.symm)
    have h := R.hat_leaf_exterior_parity hG c hy hx.1 (fun h => hx.2.1 h.symm) P
      (by
        rw [hPI]
        intro z hz
        have he : z=m := hz
        exact Or.inl (he.symm ▸ hm.2))
    omega
  · intro hmk
    obtain ⟨a,ha⟩ := hxX
    have hxk : x≠k := fun he => originalX_not_K ⟨a,ha⟩ (he.symm ▸ hk.1)
    exact independent_pair_no_shared_base (squareFree_of_evenHoleFree hG)
      hm.2 hm.1.symm hmk hxk hx.2.2 ha.2.1
      ((ha.2.2 a ha.2.1).2 rfl) (c.oneBase_sees_large a ⟨x,Or.inl ha⟩ k hk.1)

/-- The two equal-length paths from the selected attachments to an
odd leaf force incompatible parities. This formulation is also
usable with a shorter connector supplied by another construction. -/
theorem HatRim.odd_leaf_two_prefix_impossible {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {f y k z : V} (hf : f ∈ antineighborhood G H)
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hfy : G.Adj f y) (hfk : G.Adj f k)
    (hz : z ∈ R.pivotLeaves y k 1)
    (P : InducedPath G f z) (hp : 1 ≤ P.length)
    (hI : P.interior ⊆ pivotResidual G H y k ∪ R.pivotLeaves y k 0) : False := by
  have hP (t : V) (ht : t ∈ P.support) (hne : t≠f) :
      (¬ G.Adj t y ∧ ¬ G.Adj t k) := by
    rcases P.support_endpoint_or_interior ht with h|h|h
    · exact False.elim (hne h)
    · exact h.symm ▸ hz.2
    · rcases hI h with h|h
      · exact h.2
      · exact h.2
  have hyout : y ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact hfy.ne.symm he
    · exact originalX_not_Y (R.leafClass_subset_X 1 hz.1) (he ▸ hy)
    · rcases hI he with hm|hx
      · exact Set.disjoint_left.mp originalY_disjoint hm.1 hy
      · exact originalX_not_Y (R.leafClass_subset_X 0 hx.1) hy
  have hkout : k ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact hfk.ne.symm he
    · exact originalX_not_K (R.leafClass_subset_X 1 hz.1) (he ▸ hk.1)
    · rcases hI he with hm|hx
      · exact Set.disjoint_left.mp originalK_disjoint hm.1 hk.1
      · exact originalX_not_K (R.leafClass_subset_X 0 hx.1) hk.1
  have hI' : P.interior ⊆ antineighborhood G H ∪ R.leafClass 0 :=
    fun t ht => (hI ht).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  obtain ⟨A,hAL,hAI,_⟩ := P.prepend_with_regions hp hyout hfy.symm
    (fun t ht hne h => (hP t ht hne).1 h.symm) hI'
  obtain ⟨B,hBL,hBI,_⟩ := P.prepend_with_regions hp hkout hfk.symm
    (fun t ht hne h => (hP t ht hne).2 h.symm) hI'
  have hAI' : A.interior ⊆ antineighborhood G H ∪ R.leafClass 0 := by
    intro t ht
    exact (hAI ht).elim (fun he => Or.inl (he.symm ▸ hf)) id
  have hBI' : B.interior ⊆ antineighborhood G H ∪ R.leafClass 0 := by
    intro t ht
    exact (hBI ht).elim (fun he => Or.inl (he.symm ▸ hf)) id
  have hEven := R.hat_leaf_exterior_parity hG c hy hz.1
    (fun h => hz.2.1 h.symm) A hAI'
  obtain ⟨B',hB'L,hB'I⟩ := B.exists_reverse_with_interior
  have hOdd := R.leaf_common_closure_odd hG c (by decide : 1≠0)
    hz.1 (Or.inr hk.1) B' (by omega)
    (fun t ht => (hBI' (hB'I ht)).elim (fun h => Or.inl (Or.inl h)) Or.inr)
  omega

/-- A connected residual component touching f cannot contain an
odd-class leaf. Stop the connector at the first odd leaf, not
necessarily the first leaf of either parity.

Manuscript statement: `lem:one-parity`.
-/
theorem PivotResidualComponent.no_odd_leaf {H : Set V} {R : HatRim G H}
    {f y k : V} {C : Set V} (E : PivotResidualComponent R f y k C)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    (hf : f ∈ antineighborhood G H)
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hfy : G.Adj f y) (hfk : G.Adj f k) :
    Disjoint C (R.leafClass 1) := by
  apply Set.disjoint_left.mpr
  intro x hx hx1
  have hfC : f ∉ C := by
    intro h
    rcases E.subset h with (h|h)|h
    · exact h.2.1 hfy
    · exact h.2.1 hfy
    · exact h.2.1 hfy
  have hfX : f ∉ R.leafClass 1 := by
    intro h
    obtain ⟨a,ha⟩ := R.leafClass_subset_X 1 h
    exact hf.2 a ha.2.1 ((ha.2.2 a ha.2.1).2 rfl)
  obtain ⟨z,⟨hzC,hz1⟩,P,hp,hPI,_⟩ :=
    exists_first_target_path E.connected hfC hfX E.contact ⟨x,hx,hx1⟩
  have hz : z ∈ R.pivotLeaves y k 1 := by
    rcases E.subset hzC with (h|h)|h
    · obtain ⟨a,ha⟩ := R.leafClass_subset_X 1 hz1
      exact False.elim (h.1.2 a ha.2.1 ((ha.2.2 a ha.2.1).2 rfl))
    · exact False.elim (Set.disjoint_left.mp R.leafClass_disjoint h.1 hz1)
    · exact h
  have hI : P.interior ⊆ pivotResidual G H y k ∪ R.pivotLeaves y k 0 := by
    intro t ht
    have hh := hPI ht
    rcases E.subset hh.1 with h|h
    · exact h
    · exact False.elim (hh.2 h.1)
  exact R.odd_leaf_two_prefix_impossible hG c hf hy hk hfy hfk hz P hp hI

end EvenHoleFreeGraphs
