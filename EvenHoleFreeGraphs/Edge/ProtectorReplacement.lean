module

public import EvenHoleFreeGraphs.Edge.BoundaryClosure
public import EvenHoleFreeGraphs.Core.FirstTargetPath
public import EvenHoleFreeGraphs.Core.InducedPathLift
public import EvenHoleFreeGraphs.Core.NeighborhoodMap
public import EvenHoleFreeGraphs.Construction.SingleMarker
public import EvenHoleFreeGraphs.Construction.RepresentativeCompression

/-! Assemble the replacement protector by introducing one vertex
representing the omitted path x-a-u and retaining y itself.
Lift every hole through the new vertex to an original hole of the
same parity. All neighbours of the minus component are retained. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The closed neighbourhood of the minus component. Its definition
does not depend on the attachment or gate partition. -/
def edgeReplacementOld (G : SimpleGraph V) (T : Set V) : Set V :=
  T ∪ {z | HasContact G z T}

/-- Retain y itself, rather than reintroducing it as a second marker. -/
def edgeReplacementRetained (G : SimpleGraph V) (y : V) (T : Set V) : Set V :=
  insert y (edgeReplacementOld G T)

omit [Fintype V] in
/-- Every neighbour of a vertex of `T` lies in the replacement set `edgeReplacementOld`. -/
theorem edgeReplacementOld_retains_neighbors {T : Set V} {t : V}
    (ht : t ∈ T) : G.neighborSet t ⊆ edgeReplacementOld G T :=
  fun _ hz => Or.inr ⟨t,ht,hz.symm⟩

/-- Derive the boundary partition from component closure, rather
than encoding it in the definition of the retained set.

Manuscript proof: `lem:retained-U`.
-/
theorem EdgeBoundaryData.retained_cases {x y b z : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hz : z ∈ edgeReplacementRetained G y T) :
    z = y ∨ z ∈ T ∨
      z ∈ edgeBoundaryPart G T (edgeGateSet G x y) ∨
      z ∈ edgeBoundaryPart G T (edgeLeft G x y) ∨
      z ∈ edgeBoundaryPart G T (edgeOppositeMinus G x y) ∨
      z ∈ edgeBoundaryPart G T (edgeOppositePlus G x y) ∨
      z ∈ edgeBoundaryPart G T (edgeCommon G x y) := by
  classical
  rcases hz with he|hT|hc
  · exact Or.inl he
  · exact Or.inr (Or.inl hT)
  by_cases hzT : z ∈ T
  · exact Or.inr (Or.inl hzT)
  have hzQ : z ∉ ({x,y} : Set V) := by
    obtain ⟨t,ht,hzt⟩ := hc
    exact fun h => (F.residual ht).2 z h hzt.symm
  rcases edge_exterior_cases hzQ with hm|ha|hb|hc'
  · exact Or.inr (Or.inr (Or.inl (F.residual_boundary hm hzT hc)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hc⟩)))
  · rcases D.opposite_cases hG hHole hbad hb with hp|hn
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp,hc⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hn,hc⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc',hc⟩)))))

/-- The new vertex represents the union of the retained neighbourhoods
of x and any member of U. -/
def edgeReplacementUnion (G : SimpleGraph V) (x u : V) (S : Set V) : Set S :=
  {z | G.Adj (z : V) x ∨ G.Adj (z : V) u}

/-- The replacement neighbourhood is independent of the choice of U-vertex.
Common attachments already see x, so their U-incidences are immaterial.

Manuscript statement: `lem:retained-U`.
-/
theorem EdgeBoundaryData.retained_union_contact {x y b u z : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hu : u ∈ edgeSupportUnion G x y)
    (hz : z ∈ edgeReplacementRetained G y T) :
    (G.Adj z x ∨ G.Adj z u) ↔ (G.Adj z x ∨ z ∈ edgeBoundaryL G x y T) := by
  constructor
  · rintro (hx|h)
    · exact Or.inl hx
    · rcases F.retained_cases D hG hHole hbad hz with he|hT|hk|ha|hq|hp|hc
      · exact Or.inl (he.symm ▸ D.edge.symm)
      · exact False.elim (F.unionAnticomplete u hu z hT h.symm)
      · exact Or.inr (Or.inl (Or.inl hk))
      · exact Or.inr (Or.inl (Or.inr ha))
      · exact False.elim (hq.1.2 u hu h)
      · exact Or.inr (Or.inr hp)
      · exact Or.inl hc.1.2.1
  · rintro (hx|h)
    · exact Or.inl hx
    · exact Or.inr (F.L_complete_union D hG hHole hbad h u hu)

omit [Fintype V] in
/-- No vertex of the omitted path x-a-u is retained. This follows
directly from the closed neighbourhood definition. -/
theorem EdgeBoundaryData.retained_avoids_path {x y b a u z : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (hxy : G.Adj x y)
    (ha : a ∈ edgeNonuniversal G x y) (hu : u ∈ edgeSupportUnion G x y)
    (hz : z ∈ edgeReplacementRetained G y T) :
    z ≠ x ∧ z ≠ a ∧ z ≠ u := by
  refine ⟨?_,?_,?_⟩
  · intro he
    subst z
    rcases hz with he|ht|⟨t,ht,hxt⟩
    · exact hxy.ne he
    · exact (edgeResidual_data (F.residual ht)).1 rfl
    · exact (edgeResidual_data (F.residual ht)).2.2.1 hxt.symm
  · intro he
    subst z
    rcases hz with he|ht|⟨t,ht,hat⟩
    · exact ha.1.1 (Or.inr he)
    · exact attachment_outside_residual (edgeLeft_attachment ha.1) (F.residual ht)
    · exact Set.disjoint_left.mp F.unionDisjoint
        (edgeSupport_subset_union ha ⟨hat,F.residual ht⟩) ht
  · intro he
    subst z
    rcases hz with he|ht|⟨t,ht,hut⟩
    · exact (edgeResidual_data hu.1).2.1 he
    · exact Set.disjoint_left.mp F.unionDisjoint hu ht
    · exact F.unionAnticomplete u hu t ht hut

/-- The nonneighbours of the new marker are in the minus component
or the minus attachment family. -/
theorem EdgeBoundaryData.replacement_noncontact {x y b u z : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hu : u ∈ edgeSupportUnion G x y)
    (hz : z ∈ edgeReplacementRetained G y T)
    (hx : ¬ G.Adj z x) (hnu : ¬ G.Adj z u) :
    z ∈ T ∪ edgeOppositeMinus G x y := by
  rcases F.retained_cases D hG hHole hbad hz with he|hT|hk|ha|hq|hp|hc
  · exact False.elim (hx (he.symm ▸ D.edge.symm))
  · exact Or.inl hT
  · exact False.elim (hnu (hk.1.2 u hu))
  · exact False.elim (hx ha.1.2.1)
  · exact Or.inr hq.1
  · exact False.elim (hnu (hp.1.2 u hu))
  · exact False.elim (hx hc.1.2.1)

/-- A common attachment misses some nonuniversal left attachment.
Otherwise square exclusion gives completeness to the whole left
side, contrary to the clean-component contact property. -/
theorem EdgeCounterexampleData.common_misses_some_nonuniversal {x y c : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : ¬ G.IsClique (edgeLeft G x y)) (hc : c ∈ edgeCommon G x y) :
    ∃ a ∈ edgeNonuniversal G x y, ¬ G.Adj c a := by
  classical
  by_contra hn
  have hall : ∀ a ∈ edgeNonuniversal G x y, G.Adj c a := by
    intro a ha
    by_contra h
    exact hn ⟨a,ha,h⟩
  obtain ⟨m,hm,hcm⟩ := D.properSupport c (edgeCommon_attachment hc)
  obtain ⟨T',E,_⟩ := exists_support_component hm hcm
  obtain ⟨a,ha,hmiss,_⟩ := (D.common_component_contacts hG hsmall hbad hc E).1
  exact hmiss (common_complete_nonuniversal_implies_left hG hA hc hall a ha)

/-- Lift a hole through the new vertex r. Its old exterior path has
odd length: close through x if both ends see x, through u if both see
u, and otherwise through the omitted two-edge path u-a-x. The
choice of a can depend on the x-side endpoint.

Manuscript proof: `thm:edge-induction`.
-/
theorem EdgeBoundaryData.replacement_lift_odd {x y b u s t : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : ¬ G.IsClique (edgeLeft G x y))
    (hu : u ∈ edgeSupportUnion G x y)
    (P : InducedPath G s t) (hp : 2 ≤ P.length)
    (hret : P.support ⊆ edgeReplacementRetained G y T)
    (hs : G.Adj s x ∨ G.Adj s u) (ht : G.Adj t x ∨ G.Adj t u)
    (hmiss : ∀ z ∈ P.interior, ¬ G.Adj z x ∧ ¬ G.Adj z u) :
    P.length % 2 = 1 := by
  classical
  have hsS := hret (P.mem_support_iff_index.mpr
    ⟨0,Nat.zero_le _,P.vertexAt_zero⟩)
  have htS := hret (P.mem_support_iff_index.mpr
    ⟨P.length,le_rfl,P.vertexAt_last⟩)
  have hI : P.interior ⊆ T ∪ edgeOppositeMinus G x y := by
    intro z hz
    have hzS : z ∈ edgeReplacementRetained G y T :=
      hret (by obtain ⟨i,_,_,he⟩ := hz; exact ⟨i,he⟩)
    exact F.replacement_noncontact D hG hHole hbad hu hzS
      (hmiss z hz).1 (hmiss z hz).2
  obtain ⟨a₀,ha₀,_,_,_,_⟩ := edgeNonuniversal_pair hA
  have htwo (v : V) (hvo : v ∉ edgeReplacementRetained G y T)
      (hsv : G.Adj s v) (htv : G.Adj t v)
      (hvi : ∀ z ∈ P.interior, ¬ G.Adj z v) : P.length%2=1 := by
    apply inducedPath_sector_odd hG P (by omega) hsv htv.symm
    · intro h
      exact hvo (hret (by obtain ⟨i,_,_,he⟩ := h; exact ⟨i,he⟩))
    · exact fun z hz h => hvi z hz h.symm
  by_cases hx : G.Adj s x ∧ G.Adj t x
  · exact htwo x (fun h => (F.retained_avoids_path D.edge ha₀ hu h).1 rfl)
      hx.1 hx.2 (fun z hz => (hmiss z hz).1)
  by_cases hU : G.Adj s u ∧ G.Adj t u
  · exact htwo u (fun h => (F.retained_avoids_path D.edge ha₀ hu h).2.2 rfl)
      hU.1 hU.2 (fun z hz => (hmiss z hz).2)
  -- Mixed ends: orient the exterior from the U-only end to the x-only end.
  have mixed {v w : V} (Q : InducedPath G v w) (hQ : 2 ≤ Q.length)
      (hQS : Q.support ⊆ edgeReplacementRetained G y T)
      (hQI : Q.interior ⊆ T ∪ edgeOppositeMinus G x y)
      (hvS : v ∈ edgeReplacementRetained G y T)
      (hwS : w ∈ edgeReplacementRetained G y T)
      (hvu : G.Adj v u) (hvx : ¬ G.Adj v x)
      (hwx : G.Adj w x) (hwu : ¬ G.Adj w u) :
      Q.length%2=1 := by
    have hvL := ((F.retained_union_contact D hG hHole hbad hu hvS).1
      (Or.inr hvu)).resolve_left hvx
    have hchoose : ∃ a ∈ edgeNonuniversal G x y, ¬ G.Adj w a := by
      rcases F.retained_cases D hG hHole hbad hwS with he|hT|hk|ha|hq|hp|hc
      · exact ⟨a₀,ha₀,fun h => ha₀.1.2.2 (he ▸ h.symm)⟩
      · exact False.elim ((edgeResidual_data (F.residual hT)).2.2.1 hwx)
      · exact False.elim ((edgeResidual_data hk.1.1.1).2.2.1 hwx)
      · exact False.elim (hwu ((F.left_complete_union D hG hHole hbad ha).2 u hu))
      · exact False.elim (hq.1.1.2.2 hwx)
      · exact False.elim (hp.1.1.2.2 hwx)
      · exact D.common_misses_some_nonuniversal hG hsmall hbad hA hc.1
    obtain ⟨a,ha,hwa⟩ := hchoose
    obtain ⟨u',hu',hau⟩ := D.effective a (edgeLeft_attachment ha.1)
    have hU' := edgeSupport_subset_union ha ⟨hau,hu'⟩
    have hvu' := F.L_complete_union D hG hHole hbad hvL u' hU'
    have hwaNe : w ≠ a := (F.retained_avoids_path D.edge ha hU' hwS).2.1
    have hwu' : ¬ G.Adj w u' := fun h =>
      hwa (shared_protector_adj (squareFree_of_evenHoleFree hG) hu'
        (Or.inl rfl) hwaNe hwx ha.1.2.1 h hau)
    have hva : ¬ G.Adj v a := by
      rcases hvL with (hk|hl)|hp
      · exact gate_misses_nonuniversal hk.1 ha
      · exact False.elim (hvx hl.1.2.1)
      · exact fun h => edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG)
          D.edge a ha.1 v hp.1.1 h.symm
    have havoids (z : V) (hz : z ∈ Q.support) :=
      F.retained_avoids_path D.edge ha hU' (hQS hz)
    have huout : u' ∉ Q.support := fun h => (havoids u' h).2.2 rfl
    have haout : a ∉ Q.support := fun h => (havoids a h).2.1 rfl
    have hxout : x ∉ Q.support := fun h => (havoids x h).1 rfl
    have hUcontact (z : V) (hz : z ∈ Q.support) : G.Adj z u' ↔ z=v := by
      constructor
      · intro h
        rcases Q.support_endpoint_or_interior hz with he|he|hi
        · exact he
        · exact False.elim (hwu' (he ▸ h))
        · exact False.elim ((F.closure_interior_misses hG D.edge ha ⟨hau,hu'⟩ (hQI hi)).1 h)
      · intro he
        exact he.symm ▸ hvu'
    have hXcontact (z : V) (hz : z ∈ Q.support) : G.Adj z x ↔ z=w := by
      constructor
      · intro h
        rcases Q.support_endpoint_or_interior hz with he|he|hi
        · exact False.elim (hvx (he ▸ h))
        · exact he
        · exact False.elim ((F.closure_interior_misses hG D.edge ha ⟨hau,hu'⟩ (hQI hi)).2.2 h)
      · intro he
        exact he.symm ▸ hwx
    apply path_even_closure_odd hG Q (by omega) hau.symm ha.1.2.1
      (edgeResidual_data hu').1 (edgeResidual_data hu').2.2.1
      huout haout hxout hUcontact hXcontact
    intro z hz h
    rcases Q.support_endpoint_or_interior hz with he|he|hi
    · exact hva (he ▸ h)
    · exact hwa (he ▸ h)
    · exact (F.closure_interior_misses hG D.edge ha ⟨hau,hu'⟩ (hQI hi)).2.1 h
  rcases hs with hsx|hsu
  · have htx : ¬ G.Adj t x := fun h => hx ⟨hsx,h⟩
    have htu := ht.resolve_left htx
    have hsu : ¬ G.Adj s u := fun h => hU ⟨h,htu⟩
    obtain ⟨Q,hQL,hQI⟩ := P.exists_reverse_with_interior
    have hQS : Q.support ⊆ edgeReplacementRetained G y T := by
      intro z hz
      rcases Q.support_endpoint_or_interior hz with he|he|hi
      · exact he.symm ▸ htS
      · exact he.symm ▸ hsS
      · exact hret (by obtain ⟨i,_,_,he⟩ := hQI hi; exact ⟨i,he⟩)
    have h := mixed Q (by omega) hQS (hQI.trans hI) htS hsS htu htx hsx hsu
    omega
  · have htu : ¬ G.Adj t u := fun h => hU ⟨hsu,h⟩
    have htx := ht.resolve_right htu
    have hsx : ¬ G.Adj s x := fun h => hx ⟨h,htx⟩
    exact mixed P hp hret hI hsS htS hsu hsx htx htu

/-- The graph with the single replacement vertex has no even hole:
every path avoiding the new vertex is a path of the original graph, and the
closing segment is lifted by `replacement_lift_odd`.

Manuscript proof: `thm:edge-induction`.
-/
theorem EdgeBoundaryData.replacement_union_evenHoleFree {x y b u : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : ¬ G.IsClique (edgeLeft G x y))
    (hu : u ∈ edgeSupportUnion G x y)
    [Fintype (edgeReplacementRetained G y T)] :
    EvenHoleFree (oneMarkerGraph (G.induce (edgeReplacementRetained G y T))
      (edgeReplacementUnion G x u (edgeReplacementRetained G y T))) := by
  apply oneMarker_evenHoleFree_of_lift (evenHoleFree_induce hG _)
  intro s hs t ht _ P hp hI
  apply F.replacement_lift_odd D hG hsmall hHole hbad hA hu P.liftInduced hp
  · rintro z ⟨i,he⟩
    change (P.vertices i : V) = z at he
    exact he ▸ (P.vertices i).property
  · exact hs
  · exact ht
  · intro z hz
    rw [P.liftInduced_interior] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have h := hI hw
    exact ⟨fun h' => h (Or.inl h'),fun h' => h (Or.inr h')⟩

/-- Retain the minus component, its boundary, and y. Introduce just
one vertex r, representing the omitted path x-a-u. The new protecting
edge ry has antineighbourhood exactly the minus component.

Manuscript proof: `thm:edge-induction`.
-/
theorem EdgeBoundaryData.replacement_impossible {x y b : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : ¬ G.IsClique (edgeLeft G x y)) : False := by
  classical
  obtain ⟨u,hu⟩ := D.support_union_nonempty hA
  obtain ⟨a,ha,_,_,_,_⟩ := edgeNonuniversal_pair hA
  let S := edgeReplacementRetained G y T
  let : Fintype S := Fintype.ofFinite S
  let W := S ⊕ Unit
  let N := edgeReplacementUnion G x u S
  let J := oneMarkerGraph (G.induce S) N
  let r : W := Sum.inr ()
  let y' : W := Sum.inl ⟨y,Or.inl rfl⟩
  let Q : Set W := {r,y'}
  have hry : J.Adj r y' := Or.inl D.edge.symm
  have hQ := adjacent_pair_protector hry
  have hJ : EvenHoleFree J :=
    F.replacement_union_evenHoleFree D hG hsmall hHole hbad hA hu
  -- Embed the new vertex as x. The nonuniversal attachment a is omitted.
  let e : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hxout : x ∉ Set.range e := by
    rintro ⟨z,hz⟩
    change (z : V) = x at hz
    exact (F.retained_avoids_path D.edge ha hu z.property).1 hz
  let emb := representativeEmbedding e x hxout
  have hcard : Fintype.card W < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective emb emb.injective
    intro hsurj
    obtain ⟨z,hz⟩ := hsurj a
    cases z with
    | inl z =>
      exact (F.retained_avoids_path D.edge ha hu z.property).2.1 hz
    | inr z =>
      exact ha.1.1 (Or.inl hz.symm)
  have hres (z : S) : Sum.inl z ∈ antineighborhood J Q ↔ (z:V) ∈ T := by
    constructor
    · intro h
      have hN : z ∉ N := h.2 r (Or.inl rfl)
      have hy : ¬ G.Adj (z:V) y := h.2 y' (Or.inr rfl)
      rcases F.replacement_noncontact D hG hHole hbad hu z.property
          (fun h' => hN (Or.inl h')) (fun h' => hN (Or.inr h')) with ht|hq
      · exact ht
      · exact False.elim (hy hq.1.2.1)
    · intro ht
      have hm := F.residual ht
      have hy := (edgeResidual_data hm).2.2.2
      have hx := (edgeResidual_data hm).2.2.1
      have hnu : ¬ G.Adj (z:V) u := fun h => F.unionAnticomplete u hu (z:V) ht h.symm
      refine ⟨?_,?_⟩
      · rintro (he|he)
        · change (Sum.inl z : W) = Sum.inr () at he
          have hne : (Sum.inl z : W) ≠ Sum.inr () := by simp
          exact hne he
        · exact (edgeResidual_data hm).2.1 (congrArg Subtype.val (Sum.inl.inj he))
      · rintro w (he|he)
        · subst w
          exact fun h => h.elim hx hnu
        · subst w
          exact hy
  obtain ⟨m,hm⟩ := F.component.nonempty
  have hnd : (antineighborhood J Q).Nonempty :=
    ⟨Sum.inl ⟨m,Or.inr (Or.inl hm)⟩,(hres _).2 hm⟩
  obtain ⟨v,hv,hgood⟩ := (hsmall W J hcard hJ).2 Q hQ.1 hQ.2 hnd
  cases v with
  | inr i =>
    cases i
    exact hv.1 (Or.inl rfl)
  | inl z =>
    have hz := (hres z).1 hv
    have hfull : G.neighborSet (z:V) ⊆ S :=
      fun _ hw => Or.inr (edgeReplacementOld_retains_neighbors hz hw)
    exact hbad z (F.residual hz)
      (bisimplicial_of_retained_embedding (fun w : S => (Sum.inl w : W))
        (fun _ _ h => Sum.inl.inj h) hgood hfull
        (fun _ h => h) (fun _ _ _ _ h => h))

end EvenHoleFreeGraphs
