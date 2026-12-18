module

public import EvenHoleFreeGraphs.Core.Induced
public import EvenHoleFreeGraphs.Core.Theta
public import EvenHoleFreeGraphs.Core.Holes

/-! Protected components and components of a retained set. Distinct components are
disjoint or anticomplete, and each vertex of the set lies in one. Used by the
pivot, descent and edge component arguments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The protected component of a residual vertex `s`: a protected region
containing `s` that is cut-connected. -/
theorem exists_protected_component {Q : Set V} {s : V}
    (hs : s ∈ antineighborhood G Q) :
    ∃ C : Set V, ProtectedRegion G Q C ∧ CutConnected G C ∧ s ∈ C := by
  let R := antineighborhood G Q
  let L := G.induce R
  let s' : R := ⟨s, hs⟩
  let C : Set V := {x | ∃ hx : x ∈ R, L.Reachable s' ⟨x, hx⟩}
  have hsC : s ∈ C := ⟨hs, SimpleGraph.Reachable.refl _⟩
  have hC : ProtectedRegion G Q C := by
    refine ⟨⟨s, hsC⟩, ?_, ?_⟩
    · intro x hx
      exact hx.choose
    · intro x hx y hy hxy
      obtain ⟨hxR, hreach⟩ := hx
      exact ⟨hy, hreach.trans (show L.Adj ⟨x, hxR⟩ ⟨y, hy⟩ from hxy).reachable⟩
  refine ⟨C, hC, ?_, hsC⟩
  intro W hhit hclosed
  obtain ⟨x, hxC, hxW⟩ := hhit
  obtain ⟨hxR, hxreach⟩ := hxC
  let x' : R := ⟨x, hxR⟩
  have hprop (t : R) (ht : L.Reachable x' t) : (t : V) ∈ C ∩ W := by
    have hr := (L.reachable_iff_reflTransGen x' t).1 ht
    clear ht
    induction hr with
    | refl => exact ⟨⟨hxR, hxreach⟩, hxW⟩
    | @tail u v _ huv ih =>
      have hvC := hC.closed u.val ih.1 v.val v.property huv
      exact ⟨hvC, hclosed u.val ih v.val hvC huv⟩
  intro y hyC
  obtain ⟨hyR, hyreach⟩ := hyC
  exact (hprop ⟨y, hyR⟩ (hxreach.symm.trans hyreach)).2

omit [Fintype V] in
/-- A closed protected region `S` is disjoint from any cut-connected subset `T`
of the antineighbourhood that has a vertex outside `S`. -/
theorem protected_components_disjoint {Q S T : Set V}
    (hS : ProtectedRegion G Q S) (hTc : CutConnected G T)
    (hT : T ⊆ antineighborhood G Q) {t : V} (htT : t ∈ T) (htS : t ∉ S) :
    Disjoint S T := by
  apply Set.disjoint_left.mpr
  intro x hxS hxT
  have hsub : T ⊆ S :=
    hTc S ⟨x, hxT, hxS⟩ (fun u hu v hv huv => hS.closed u hu.2 v (hT hv) huv)
  exact htS (hsub htT)

/-- An induced hole is connected in the project's cut formulation. -/
theorem hole_cutConnected {H : Set V} (hH : IsHole G H) :
    CutConnected G H := by
  intro R hhit hclosed y hy
  by_contra hyR
  obtain ⟨x, hxH, z, hzH, hxR, hzR, hxz⟩ :=
    hole_crosses_cut hH hhit ⟨y, hy, hyR⟩
  exact hzR (hclosed x ⟨hxH, hxR⟩ z hzH hxz)

omit [Fintype V] in
/-- A connected subset of the residual lies in the protected component
of any one of its vertices. -/
theorem exists_protected_component_containing {H A : Set V}
    (hA : A.Nonempty) (hAc : CutConnected G A)
    (hAR : A ⊆ antineighborhood G H) :
    ∃ C : Set V, ProtectedRegion G H C ∧ CutConnected G C ∧ A ⊆ C := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨C, hC, hc, hsC⟩ := exists_protected_component (hAR hs)
  exact ⟨C, hC, hc, hAc C ⟨s, hs, hsC⟩
    (fun x hx y hy hxy => hC.closed x hx.2 y (hAR hy) hxy)⟩

omit [Fintype V] in
/-- A boundary vertex of a protected region which is not in the region
has a neighbour on the protected set. -/
theorem ProtectedRegion.boundary_contacts_protected {H C : Set V}
    (hr : ProtectedRegion G H C) {v : V}
    (hv : v ∉ C) (hc : HasContact G v C) :
    HasContact G v H := by
  classical
  obtain ⟨c, hC, hvc⟩ := hc
  have hvH : v ∉ H := fun hh => (hr.subset hC).2 v hh hvc.symm
  by_contra hn
  have hvR : v ∈ antineighborhood G H :=
    ⟨hvH, fun h hh hvh => hn ⟨h, hh, hvh⟩⟩
  exact hv (hr.closed c hC v hvR hvc.symm)

/-- A component of an arbitrary retained set, with closure only
inside that set.

Manuscript statement: `obs:component`.
-/
structure RegionComponent (G : SimpleGraph V) (S C : Set V) : Prop where
  nonempty : C.Nonempty
  subset : C⊆S
  connected : CutConnected G C
  closed : ∀ a∈C, ∀ b∈S, G.Adj a b → b∈C

omit [Fintype V] in
/-- Every vertex of `S` lies in some component of `S`. -/
theorem exists_region_component {S : Set V} {s : V} (hs : s∈S) :
    ∃ C, RegionComponent G S C ∧ s∈C := by
  classical
  let s' : S := ⟨s,hs⟩
  have hs' : s'∈antineighborhood (G.induce S) (∅ : Set S) := by
    simp [antineighborhood]
  obtain ⟨T,hT,hTc,hsT⟩ := exists_protected_component hs'
  let C := Subtype.val '' T
  have hsC : s∈C := ⟨s',hsT,rfl⟩
  refine ⟨C,⟨⟨s,hsC⟩,?_,?_,?_⟩,hsC⟩
  · rintro z ⟨z',_,rfl⟩
    exact z'.property
  · intro R hhit hclosed z hz
    obtain ⟨w,⟨w',hw',rfl⟩,hwR⟩ := hhit
    have hsub := hTc (Subtype.val ⁻¹' R) ⟨w',hw',hwR⟩ (by
      intro a ha b hb hab
      exact hclosed a ⟨⟨a,ha.1,rfl⟩,ha.2⟩ b ⟨b,hb,rfl⟩ hab)
    obtain ⟨z',hz',rfl⟩ := hz
    exact hsub hz'
  · rintro a ⟨a',ha',rfl⟩ b hb hab
    let b' : S := ⟨b,hb⟩
    exact ⟨b',hT.closed a' ha' b' (by simp [antineighborhood]) hab,rfl⟩

omit [Fintype V] in
/-- A cut-connected subset of `S` lies in some component of `S`. -/
theorem exists_region_component_containing {S U : Set V}
    (hUn : U.Nonempty) (hUc : CutConnected G U) (hUS : U⊆S) :
    ∃ E, RegionComponent G S E ∧ U⊆E := by
  obtain ⟨u,hu⟩ := hUn
  obtain ⟨E,hE,huE⟩ := exists_region_component (G:=G) (hUS hu)
  exact ⟨E,hE,hUc E ⟨u,hu,huE⟩
    (fun a ha b hb hab => hE.closed a ha.2 b (hUS hb) hab)⟩

omit [Fintype V] in
/-- Components `E` and `D` of `S` are disjoint when some vertex of `D` lies outside `E`. -/
theorem RegionComponent.disjoint_of_not_mem {S E D : Set V}
    (hE : RegionComponent G S E) (hD : RegionComponent G S D)
    {d : V} (hd : d∈D) (hdE : d∉E) : Disjoint E D := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  exact hdE (hD.connected E ⟨u,hv,hu⟩
    (fun a ha b hb hab => hE.closed a ha.2 b (hD.subset hb) hab) hd)

omit [Fintype V] in
/-- Disjoint components of `S` are anticomplete.

Manuscript proof: `thm:edge-induction`.
-/
theorem RegionComponent.anticomplete_of_disjoint {S E D : Set V}
    (hE : RegionComponent G S E) (hD : RegionComponent G S D)
    (hd : Disjoint E D) : Anticomplete G E D := by
  intro a ha b hb hab
  exact Set.disjoint_left.mp hd (hE.closed a ha b (hD.subset hb) hab) hb

end EvenHoleFreeGraphs
