module

public import EvenHoleFreeGraphs.Hole.OneParityResidual
public import EvenHoleFreeGraphs.Hole.PivotRestoration

/-! Extract the original-vertex component certificate from the
completed graph. The local certificate is purely graph-theoretic. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The original vertices of a set in a marker graph, without
requiring a default original vertex for the markers. -/
def oldPart {H : Set V} (S : Set ((Hᶜ : Set V) ⊕ Bool)) : Set V :=
  {v | ∃ hv : v ∉ H, Sum.inl ⟨v,hv⟩∈S}

omit [Fintype V] in
/-- A vertex lies in `oldPart S` exactly when its left injection lies in `S`. -/
theorem oldPart_mem_iff {H : Set V} {S : Set ((Hᶜ : Set V) ⊕ Bool)}
    (x : (Hᶜ : Set V)) : (x:V) ∈ oldPart S ↔ Sum.inl x ∈ S := by
  constructor
  · rintro ⟨h,hS⟩
    exact hS
  · exact fun h => ⟨x.property,h⟩

/-- A leaf-class vertex is neither a hat attachment nor in large class one. -/
theorem HatRim.leafClass_plain {H : Set V} (R : HatRim G H)
    {x : V} {ε : ℕ} (hx : x ∈ R.leafClass ε) :
    x ∉ originalY G H ∧ x ∉ R.largeClass 1 :=
  ⟨originalX_not_Y (R.leafClass_subset_X ε hx),
    fun hk => originalX_not_K (R.leafClass_subset_X ε hx) hk.1⟩

/-- The residual of the selected edge has exactly three classes.
In particular all its vertices are original and all edges between
them are original. -/
theorem HatRim.pivot_residual_old_iff {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {y k : V}
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (x : (Hᶜ : Set V)) :
    Sum.inl x ∈ antineighborhood (R.completedGraph hG D)
      ({Sum.inl ⟨y,(originalY_attachment hy).1⟩,
        Sum.inl ⟨k,(originalK_attachment hk.1).1⟩} : Set _) ↔
      (x:V) ∈ pivotResidual G H y k ∪ R.pivotLeaves y k 0 ∪ R.pivotLeaves y k 1 := by
  let y' : (Hᶜ : Set V) ⊕ Bool := Sum.inl ⟨y,(originalY_attachment hy).1⟩
  let k' : (Hᶜ : Set V) ⊕ Bool := Sum.inl ⟨k,(originalK_attachment hk.1).1⟩
  let J := R.completedGraph hG D
  change Sum.inl x ∈ antineighborhood J ({y',k'} : Set _) ↔ _
  constructor
  · intro hx
    have hmissY : ¬ G.Adj (x:V) y := fun h => hx.2 y' (Or.inl rfl) (Or.inl h)
    have hmissK : ¬ G.Adj (x:V) k := fun h => hx.2 k' (Or.inr rfl) (Or.inl h)
    rcases R.exterior_cases D.claims x with hm|hy'|hp|hq|hk'
    · exact Or.inl (Or.inl ⟨hm,hmissY,hmissK⟩)
    · exact False.elim (hx.2 k' (Or.inr rfl) (Or.inr (Or.inr ⟨hy',hk⟩)))
    · exact Or.inl (Or.inr ⟨hp,hmissY,hmissK⟩)
    · exact Or.inr ⟨hq,hmissY,hmissK⟩
    · have hne : (x:V)≠k := by
        intro he
        exact hx.1 (Or.inr (congrArg Sum.inl (Subtype.ext he)))
      exact False.elim (hmissK (D.claims.large_clique hk' hk.1 hne))
  · intro hx
    have hdata : (x:V) ∉ originalY G H ∧ (x:V) ∉ originalK G H ∧
        ¬ G.Adj (x:V) y ∧ ¬ G.Adj (x:V) k := by
      rcases hx with (hm|hp)|hq
      · exact ⟨fun h => Set.disjoint_left.mp originalY_disjoint hm.1 h,
          fun h => Set.disjoint_left.mp originalK_disjoint hm.1 h,hm.2⟩
      · exact ⟨originalX_not_Y (R.leafClass_subset_X 0 hp.1),
          originalX_not_K (R.leafClass_subset_X 0 hp.1),hp.2⟩
      · exact ⟨originalX_not_Y (R.leafClass_subset_X 1 hq.1),
          originalX_not_K (R.leafClass_subset_X 1 hq.1),hq.2⟩
    obtain ⟨hnY,hnK,hny,hnk⟩ := hdata
    refine ⟨?_,?_⟩
    · rintro (he|he)
      · exact hnY ((congrArg Subtype.val (Sum.inl.inj he)).symm ▸ hy)
      · exact hnK ((congrArg Subtype.val (Sum.inl.inj he)).symm ▸ hk.1)
    · intro z hz h
      rcases hz with he|he
      · rw [he] at h
        exact hny ((R.completed_plain_adj hG D x _ hnY (fun h => hnK h.1)).1 h)
      · rw [he] at h
        exact hnk ((R.completed_plain_adj hG D x _ hnY (fun h => hnK h.1)).1 h)

/-- Both markers see k and hence neither belongs to the selected
edge's residual. -/
theorem HatRim.marker_not_pivot_residual {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {y k : V}
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1) (b : Bool) :
    Sum.inr b ∉ antineighborhood (R.completedGraph hG D)
      ({Sum.inl ⟨y,(originalY_attachment hy).1⟩,
        Sum.inl ⟨k,(originalK_attachment hk.1).1⟩} : Set _) := by
  intro h
  apply h.2 (Sum.inl ⟨k,(originalK_attachment hk.1).1⟩) (Or.inr rfl)
  cases b
  · exact Or.inr hk.1
  · exact Or.inr hk.1

/-- Extract the protected component `C` of `J - N_J[{y, k}]` containing
the residual claw leaf via `exists_pivot_region`, and package its original
vertex set as a `PivotResidualComponent`. -/
theorem HatRim.exists_pivot_component_certificate {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G)
    (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {f y k b : V}
    (P : CriticalHatPivot G R (R.goodFamily hG D) f y k b) :
    ∃ C : Set ((Hᶜ : Set V) ⊕ Bool),
      ProtectedRegion (R.completedGraph hG D)
        ({Sum.inl ⟨y,(originalY_attachment P.hat).1⟩,
          Sum.inl ⟨k,(originalK_attachment P.large.1).1⟩} : Set _) C ∧
      PivotResidualComponent R f y k (oldPart C) := by
  classical
  let W := (Hᶜ : Set V) ⊕ Bool
  let J := R.completedGraph hG D
  obtain ⟨hfM,hgood⟩ := P.good
  let f' : W := Sum.inl ⟨f,hfM.1⟩
  let y' : W := Sum.inl ⟨y,(originalY_attachment P.hat).1⟩
  let k' : W := Sum.inl ⟨k,(originalK_attachment P.large.1).1⟩
  let b' : W := Sum.inl ⟨b,P.residual.1⟩
  let Q : Set W := {y',k'}
  let E := antineighborhood J Q
  let T := pivotResidual G H y k ∪ R.pivotLeaves y k 0 ∪ R.pivotLeaves y k 1
  obtain ⟨_,_,_,hfy,hfk,hfb,_,hny,hnk⟩ := P.claw
  have hbR : b ∈ pivotResidual G H y k :=
    ⟨P.residual,fun h => hny h.symm,fun h => hnk h.symm⟩
  have hiff (x : (Hᶜ : Set V)) : Sum.inl x ∈ E ↔ (x:V) ∈ T :=
    R.pivot_residual_old_iff hG D P.hat P.large x
  have hnoMarker (t : Bool) : Sum.inr t ∉ E :=
    R.marker_not_pivot_residual hG D P.hat P.large t
  have hbE : b' ∈ E := (hiff _).2 (Or.inl (Or.inl hbR))
  have hB : (J.neighborSet f' ∩ E).Nonempty := ⟨b',Or.inl hfb,hbE⟩
  have hJ := R.completedGraph_evenHoleFree hG D
  obtain ⟨C,hC,hCc,hBC,_⟩ := exists_pivot_region (squareFree_of_evenHoleFree hJ)
    hgood (show Q.Nonempty from ⟨y',Or.inl rfl⟩)
    (show Q ⊆ J.neighborSet f' from by
      rintro q (he|he)
      · exact he.symm ▸ (show J.Adj f' y' from Or.inl hfy)
      · exact he.symm ▸ (show J.Adj f' k' from Or.inl hfk)) hB
  have hCsub : oldPart C ⊆ T := by
    rintro x ⟨hx,hxC⟩
    exact (hiff ⟨x,hx⟩).1 (hC.subset hxC)
  have hold (z : W) (hz : z ∈ C) : ∃ x : (Hᶜ : Set V), z=Sum.inl x := by
    cases z with
    | inl x => exact ⟨x,rfl⟩
    | inr t => exact False.elim (hnoMarker t (hC.subset hz))
  have hplain (x : (Hᶜ : Set V)) (hx : (x:V) ∈ T) :
      (x:V) ∉ originalY G H ∧ (x:V) ∉ R.largeClass 1 := by
    rcases hx with (hm|hp)|hq
    · exact ⟨fun h => Set.disjoint_left.mp originalY_disjoint hm.1 h,
        fun h => Set.disjoint_left.mp originalK_disjoint hm.1 h.1⟩
    · exact R.leafClass_plain hp.1
    · exact R.leafClass_plain hq.1
  have hcontact : HasContact G f (oldPart C) :=
    ⟨b,⟨P.residual.1,hBC ⟨Or.inl hfb,hbE⟩⟩,hfb⟩
  have hconn : CutConnected G (oldPart C) := by
    intro S hhit hclosed x hx
    let S' : Set W := {z | ∃ t : (Hᶜ : Set V), z=Sum.inl t ∧ (t:V) ∈ S}
    obtain ⟨r,⟨hr,hrC⟩,hrS⟩ := hhit
    have hs : (C∩S').Nonempty := ⟨Sum.inl ⟨r,hr⟩,hrC,⟨r,hr⟩,rfl,hrS⟩
    have hsub : C ⊆ S' := hCc S' hs (by
      intro z hz w hw hzw
      obtain ⟨a,ha,haS⟩ := hz.2
      obtain ⟨b,hb⟩ := hold w hw
      have haC : Sum.inl a ∈ C := ha ▸ hz.1
      have hbC : Sum.inl b ∈ C := hb ▸ hw
      have ha' := (oldPart_mem_iff a).2 haC
      have hb' := (oldPart_mem_iff b).2 hbC
      have hp := hplain a (hCsub ha')
      have habJ : J.Adj (Sum.inl a) (Sum.inl b) := by
        rw [← ha,← hb]
        exact hzw
      have hab : G.Adj (a:V) (b:V) :=
        (R.completed_plain_adj hG D a b hp.1 hp.2).1 habJ
      exact ⟨b,hb,hclosed a ⟨ha',haS⟩ b hb' hab⟩)
    obtain ⟨hxH,hxC⟩ := hx
    obtain ⟨t,ht,htS⟩ := hsub hxC
    have he := congrArg Subtype.val (Sum.inl.inj ht)
    have h' : (t:V) = x := he.symm
    rw [h'] at htS
    exact htS
  refine ⟨C,hC,⟨hCsub,hconn,hcontact,?_,?_⟩⟩
  · intro x hx z hz hxz
    obtain ⟨hxH,hxC⟩ := hx
    have hzH : z ∉ H := by
      rcases hz with (hm|hp)|hq
      · exact hm.1.1
      · exact (originalX_attachment (R.leafClass_subset_X 0 hp.1)).1
      · exact (originalX_attachment (R.leafClass_subset_X 1 hq.1)).1
    exact ⟨hzH,hC.closed _ hxC _ ((hiff ⟨z,hzH⟩).2 hz) (Or.inl hxz)⟩
  · intro m hm hfm
    exact ⟨hm.1.1,hBC ⟨Or.inl hfm,(hiff ⟨m,hm.1.1⟩).2 (Or.inl (Or.inl hm))⟩⟩

end EvenHoleFreeGraphs
