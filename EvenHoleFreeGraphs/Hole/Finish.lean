module

public import EvenHoleFreeGraphs.Hole.CommonBoundarySide
public import EvenHoleFreeGraphs.Induction.CounterexampleReductions

/-! The final protected-hole restriction.
Retain the desired residual T and the closed neighbourhood of
the new protecting edge. A further strict order decrease is
unnecessary, since the completion is already smaller. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The canonical restriction retains T and the closed neighbourhood
of the new edge p-a. Its antineighbourhood is exactly T. The
boundary hypothesis ensures that a vertex in T missing f has no
omitted neighbours; at a neighbour of f the anchored restoration
theorem applies. The restriction need only be smaller than G,
not strictly smaller than J.

Manuscript proof: `thm:hole-induction`.
-/
theorem exists_good_by_pivot_restriction {W : Type u} [Fintype W]
    {J : SimpleGraph W} {f y k p a : W} {C T : Set W}
    (hJ : EvenHoleFree J) (hsmall : SmallerGraphs V)
    (hord : Fintype.card W < Fintype.card V)
    (hf : Bisimplicial J f)
    (hfy : J.Adj f y) (hfk : J.Adj f k)
    (hC : ProtectedRegion J ({y,k} : Set W) C)
    (ha : a ∈ ({y,k} : Set W)) (hpa : J.Adj p a)
    (hTn : T.Nonempty) (hTC : T ⊆ C)
    (hT : T ⊆ antineighborhood J ({p,a} : Set W))
    (hkeep : C ⊆ T∪(antineighborhood J ({p,a} : Set W))ᶜ)
    (hboundary : ∀ v ∈ T, ∀ t ∈ J.neighborSet v,
      t ∉ T → t ∈ antineighborhood J ({p,a} : Set W) → J.Adj f v) :
    ∃ v ∈ T, Bisimplicial J v := by
  classical
  let Q : Set W := {p,a}
  let S : Set W := T∪(antineighborhood J Q)ᶜ
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨hQ,hcard⟩ := adjacent_pair_protector hpa
  have hQS : Q ⊆ S := fun _ h => Or.inr (fun ht => ht.1 h)
  have hres (v : S) :
      v ∈ antineighborhood (J.induce S) {q : S | (q:W) ∈ Q} ↔ (v:W) ∈ T := by
    rw [antineighborhood_induce_iff hQS]
    exact ⟨fun h => v.property.resolve_right (fun hn => hn h),fun h => hT h⟩
  obtain ⟨t,ht⟩ := hTn
  let t' : S := ⟨t,Or.inl ht⟩
  have hle : Fintype.card S ≤ Fintype.card W :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hcl := small_clique_induce (S := S) hQ hcard
  obtain ⟨v,hv,hgood⟩ :=
    (hsmall S (J.induce S) (hle.trans_lt hord) (evenHoleFree_induce hJ S)).2
      _ hcl.1 hcl.2 ⟨t',(hres t').2 ht⟩
  have hvT := (hres v).1 hv
  refine ⟨v,hvT,?_⟩
  by_cases hfv : J.Adj f (v:W)
  · have hfa : J.Adj f a := ha.elim (fun h => h.symm ▸ hfy) (fun h => h.symm ▸ hfk)
    have hfS : f ∈ S := Or.inr (fun h => h.2 a (Or.inr rfl) hfa)
    have hfQ : ({y,k} : Set W) ⊆ J.neighborSet f := by
      rintro q (he|he)
      · exact he.symm ▸ hfy
      · exact he.symm ▸ hfk
    apply anchored_pivot_restoration (squareFree_of_evenHoleFree hJ) hf
      hfQ hfv (hTC hvT) hC ha hfS
      (fun _ h => hkeep h.2) _ hgood
    intro d hd
    have hdQ : d ∈ antineighborhood J Q := by
      by_contra hn
      exact hd.2 (Or.inr hn)
    exact hdQ.2 a (Or.inr rfl)
  · apply bisimplicial_of_induce _ hgood
    intro z hz
    by_contra hn
    have hzT : z ∉ T := fun h => hn (Or.inl h)
    have hzQ : z ∈ antineighborhood J Q := by
      by_contra h
      exact hn (Or.inr h)
    exact hfv (hboundary v hvT z hz hzT hzQ)

/-- Every residual vertex in the selected pivot component has
strictly fewer hat neighbours than the pivot. At a pivot neighbour
this is square exclusion in the completion. At a deeper vertex,
its component contacts an even leaf missing the pivot, so a
dominating hat--leaf connector forces each contacting hat to see
the pivot. The selected hat itself is missing throughout the residual.

Manuscript statement: `cor:hat-descent`.
-/
theorem HatRim.pivot_component_hat_support_ssubset {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (D₀ : HoleCounterexampleData G H)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m)
    [Fintype (Hᶜ : Set V)] {f y k m : V} {C : Set V}
    (E : PivotResidualComponent R f y k C)
    (hodd : Disjoint C (R.leafClass 1))
    (hf : f ∈ antineighborhood G H)
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hfy : G.Adj f y) (hfk : G.Adj f k)
    (hm : m ∈ pivotResidual G H y k) (hmC : m ∈ C) :
    supportIn G (originalY G H) m ⊂ supportIn G (originalY G H) f := by
  classical
  refine ⟨?_,?_⟩
  · intro z hz
    refine ⟨?_,hz.2⟩
    by_cases hfm : G.Adj f m
    · by_contra hn
      let W := (Hᶜ : Set V) ⊕ Bool
      let J := R.completedGraph hG D₀
      let f' : W := Sum.inl ⟨f,hf.1⟩
      let m' : W := Sum.inl ⟨m,hm.1.1⟩
      let z' : W := Sum.inl ⟨z,(originalY_attachment hz.2).1⟩
      let k' : W := Sum.inl ⟨k,(originalK_attachment hk.1).1⟩
      have hfz : f' ≠ z' := by
        intro he
        have he' : f = z := congrArg Subtype.val (Sum.inl.inj he)
        exact Set.disjoint_left.mp originalY_disjoint hf (by rw [he']; exact hz.2)
      have hmk : m' ≠ k' := by
        intro he
        have he' : m = k := congrArg Subtype.val (Sum.inl.inj he)
        exact Set.disjoint_left.mp originalK_disjoint hm.1 (by rw [he']; exact hk.1)
      exact (squareFree_of_evenHoleFree (R.completedGraph_evenHoleFree hG D₀))
        f' m' z' k' hfz hmk
        (Or.inl hfm) (Or.inl hz.1) (Or.inr (Or.inr ⟨hz.2,hk⟩)) (Or.inl hfk.symm)
        (fun h => hn ((R.completed_residual_adj hG D₀ hf
          ⟨z,(originalY_attachment hz.2).1⟩).1 h))
        (fun h => hm.2.2 ((R.completed_residual_adj hG D₀ hm.1
          ⟨k,(originalK_attachment hk.1).1⟩).1 h))
    · obtain ⟨D,hD,hmD⟩ := exists_deeper_component ⟨hm,hfm⟩
      have hDC := hD.subset_pivot_of_contact E ⟨m,hmD,hmC⟩
      obtain ⟨x,hx,hxD⟩ := R.deeper_component_contacts_leaf_local hG hsmall D₀ hbad
        E hodd hD hDC hf hy hk hfy hfk
      have hfx : ¬ G.Adj f x := by
        intro h
        exact (R.even_leaf_support_residual hG D₀.claims hy hk hx ⟨h.symm,hf⟩).2.1 hfy
      by_contra hfz
      have hregion := hat_leaf_region_dominates_off_hat hG hsmall hH D₀ hbad
        hz.2 (R.leafClass_subset_X 0 hx.1) hD.connected
        (fun _ h => (hD.subset h).1.1)
        (show HasContact G z D from ⟨m,hmD,hz.1.symm⟩) hxD hf hfz
      rcases hregion with (he|hd) | ⟨v,hv,hfv⟩
      · exact hx.2.1 (he ▸ hfy)
      · exact (hD.subset hd).1.2.1 hfy
      · rcases hv with he|hd
        · exact hfx (he ▸ hfv)
        · exact (hD.subset hd).2 hfv
  · intro h
    exact hm.2.1 (h ⟨hfy,hy⟩).1

/-- The common-side condition excludes omitted neighbours of a
vertex in the selected residual T missing the pivot f: each
candidate belongs to the global deeper boundary covered by a.
At a neighbour of f use anchored restoration, then contradict
minimum hat count in the completed graph.

Manuscript proof: `thm:hole-induction`.
-/
theorem HatRim.finish_pivot {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (D₀ : HoleCounterexampleData G H)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m)
    [Fintype (Hᶜ : Set V)] {f y k b : V}
    (P : CriticalHatPivot G R (R.goodFamily hG D₀) f y k b) : False := by
  classical
  let W := (Hᶜ : Set V) ⊕ Bool
  let J := R.completedGraph hG D₀
  obtain ⟨hfM,hgood⟩ := P.good
  have hy := P.hat
  have hk := P.large
  obtain ⟨_,_,_,hfy,hfk,hfb,_,hby,hbk⟩ := P.claw
  let f' : W := Sum.inl ⟨f,hfM.1⟩
  let y' : W := Sum.inl ⟨y,(originalY_attachment hy).1⟩
  let k' : W := Sum.inl ⟨k,(originalK_attachment hk.1).1⟩
  let p : W := Sum.inr false
  let M₀ := pivotResidual G H y k
  have hbR : b ∈ M₀ := ⟨P.residual,fun h => hby h.symm,fun h => hbk h.symm⟩
  obtain ⟨C,hC,E⟩ := R.exists_pivot_component_certificate hG D₀ P
  have hodd := E.no_odd_leaf hG D₀.claims hfM hy hk hfy hfk
  let T : Set W := {z | ∃ m : (Hᶜ : Set V), z=Sum.inl m ∧
    (m:V) ∈ M₀ ∧ (m:V) ∈ oldPart C}
  obtain ⟨a,ha,hside⟩ := R.common_deeper_boundary_side_local hG hsmall hH D₀ hbad
    E hodd hfM hy hk hfy hfk
  have haH : a ∉ H := ha.elim
    (fun h => h.symm ▸ (originalY_attachment hy).1)
    (fun h => h.symm ▸ (originalK_attachment hk.1).1)
  let a' : W := Sum.inl ⟨a,haH⟩
  have ha' : a' ∈ ({y',k'} : Set W) := by
    rcases ha with h|h
    · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
    · exact Or.inr (congrArg Sum.inl (Subtype.ext h))
  have hpa : J.Adj p a' := by
    rcases ha' with h|h
    · rw [h]
      exact Or.inl (Or.inl hy)
    · rw [h]
      exact Or.inr hk.1
  have hplain (m : (Hᶜ : Set V)) (hm : (m:V) ∈ M₀) (z : (Hᶜ : Set V)) :
      J.Adj (Sum.inl m) (Sum.inl z) ↔ G.Adj (m:V) (z:V) :=
    R.completed_residual_adj hG D₀ hm.1 z
  have hTn : T.Nonempty := ⟨Sum.inl ⟨b,P.residual.1⟩,⟨b,P.residual.1⟩,rfl,hbR,E.pivotNeighbors b hbR hfb⟩
  have hTC : T ⊆ C := by
    rintro _ ⟨m,rfl,hm⟩
    exact (oldPart_mem_iff m).1 hm.2
  let Q : Set W := {p,a'}
  have hT : T ⊆ antineighborhood J Q := by
    rintro _ ⟨m,rfl,hm⟩
    have hmC := hTC (show Sum.inl m ∈ T from ⟨m,rfl,hm⟩)
    have hmQ := hC.subset hmC
    have hmMarkers := (R.completed_residual_old_iff hG D₀ m).2 hm.1.1
    refine ⟨?_,?_⟩
    · rintro (h|h)
      · change (Sum.inl m : W) = Sum.inr false at h
        exact Sum.inl_ne_inr h
      · exact hmQ.1 (h.symm ▸ ha')
    · intro z hz hadj
      rcases hz with h|h
      · exact hmMarkers.2 p (Or.inl rfl) (h ▸ hadj)
      · exact hmQ.2 a' ha' (h ▸ hadj)
  have hkeep : C ⊆ T∪(antineighborhood J Q)ᶜ := by
    intro z hz
    rcases z with m|i
    · have hmC := (oldPart_mem_iff m).2 hz
      have hm : (m:V) ∈ M₀∪R.pivotLeaves y k 0 :=
        (E.subset hmC).resolve_right (fun h => Set.disjoint_left.mp hodd hmC h.1)
      rcases hm with hm|hm
      · exact Or.inl ⟨m,rfl,hm,hmC⟩
      · exact Or.inr (fun h => h.2 p (Or.inl rfl) (Or.inl (Or.inr hm.1)))
    · exact False.elim (R.marker_not_pivot_residual hG D₀ hy hk i (hC.subset hz))
  have hboundary (v : W) (hv : v ∈ T) (t : W) (ht : t ∈ J.neighborSet v)
      (htT : t ∉ T) (htQ : t ∈ antineighborhood J Q) : J.Adj f' v := by
    obtain ⟨m,rfl,hm⟩ := hv
    by_contra hfv
    have hfvm : ¬ G.Adj f (m:V) := fun h => hfv (Or.inl h)
    have hmD : (m:V) ∈ deeperResidual G H f y k ∩ oldPart C :=
      ⟨⟨hm.1,hfvm⟩,hm.2⟩
    rcases t with z|i
    · have htclasses : (z:V) ∈ antineighborhood G H \ M₀ ∨ (z:V) ∈ R.leafClass 1 := by
        rcases R.exterior_cases D₀.claims z with hm'|hy'|hp'|hq'|hk'
        · refine Or.inl ⟨hm',?_⟩
          intro hzR
          have hzm := (hplain m hm.1 z).1 ht
          have hzC := E.closed m hm.2 z (Or.inl (Or.inl hzR)) hzm
          exact htT ⟨z,rfl,hzR,hzC⟩
        · exact False.elim (htQ.2 p (Or.inl rfl) (Or.inl (Or.inl hy')))
        · exact False.elim (htQ.2 p (Or.inl rfl) (Or.inl (Or.inr hp')))
        · exact Or.inr hq'
        · exact False.elim (htQ.2 p (Or.inl rfl) (Or.inr hk'))
      have hzm : G.Adj (z:V) (m:V) := ((hplain m hm.1 z).1 ht).symm
      have hzD : (z:V) ∈ R.deeperBoundary y k (deeperResidual G H f y k ∩ oldPart C) :=
        ⟨⟨m,hmD,hzm⟩,htclasses⟩
      have hza := hside z hzD
      exact htQ.2 a' (Or.inr rfl) (Or.inl hza)
    · cases i
      · exact htQ.1 (Or.inl rfl)
      · exact htQ.2 p (Or.inl rfl) (by
          change (⊤ : SimpleGraph Bool).Adj true false
          decide)
  obtain ⟨v,hv,hvGood⟩ := exists_good_by_pivot_restriction
    (R.completedGraph_evenHoleFree hG D₀) hsmall R.completed_card_lt
    hgood (show J.Adj f' y' from Or.inl hfy)
    (show J.Adj f' k' from Or.inl hfk) hC ha' hpa hTn hTC hT hkeep hboundary
  obtain ⟨m,rfl,hm⟩ := hv
  have hmF : (m:V) ∈ R.goodFamily hG D₀ := ⟨hm.1.1,hvGood⟩
  have hstrict := R.pivot_component_hat_support_ssubset hG hsmall hH D₀ hbad
    E hodd hfM hy hk hfy hfk hm.1 hm.2
  exact (Nat.not_lt_of_ge (P.minHats m hmF)) (Set.ncard_lt_ncard hstrict)

/-- The protected-hole branch of simultaneous induction, with no
same-order clique-protection assumption.

Manuscript statement: `thm:hole-induction`.
-/
theorem holeConclusion_of_smaller (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) :
    HoleConclusion G := by
  classical
  intro H hH hnd
  by_contra hn
  have hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m :=
    fun m hm h => hn ⟨m,hm,h⟩
  let D := holeCounterexampleData_of_counterexample hG hsmall hH hnd hbad
  let : Fintype (Hᶜ : Set V) := Fintype.ofFinite _
  obtain ⟨R⟩ := exists_hatRim hH D.hats
  obtain ⟨f,y,k,b,P⟩ := R.exists_critical_pivot hG hsmall hH D hbad hnd
  exact R.finish_pivot hG hsmall hH D hbad P

end EvenHoleFreeGraphs
