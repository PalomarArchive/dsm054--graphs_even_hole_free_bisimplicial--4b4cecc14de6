module

public import EvenHoleFreeGraphs.Edge.GateSeparator
public import EvenHoleFreeGraphs.Edge.AllPlusSupport
public import EvenHoleFreeGraphs.Edge.CommonSupport
public import EvenHoleFreeGraphs.Edge.CounterexampleData
public import EvenHoleFreeGraphs.Connectors.TerminalPaths

/-! The external boundary of the minus component: the full gate separator and
uniform boundary contacts. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The vertices of `S` that have a contact with `T`. -/
def edgeBoundaryPart (G : SimpleGraph V) (T S : Set V) : Set V :=
  {z | z ∈ S ∧ HasContact G z T}

/-- The boundary of `T` on the gate, left and opposite-plus parts together. -/
def edgeBoundaryL (G : SimpleGraph V) (x y : V) (T : Set V) : Set V :=
  edgeBoundaryPart G T (edgeGateSet G x y) ∪ edgeBoundaryPart G T (edgeLeft G x y) ∪
    edgeBoundaryPart G T (edgeOppositePlus G x y)

/-- The component on the minus side of the separator. -/
structure EdgeBoundaryData (G : SimpleGraph V) (x y : V) (T : Set V) (b : V) : Prop where
  component : RegionComponent G (edgeResidual G x y \ edgeGateSet G x y) T
  unionDisjoint : Disjoint (edgeSupportUnion G x y) T
  unionAnticomplete : Anticomplete G (edgeSupportUnion G x y) T
  minus : b ∈ edgeOppositeMinus G x y
  contact : HasContact G b T

/-- Take a component anticomplete to U meeting a minus support.
Local gate incidence certifies that it is also a component after
removing the full gate set, as required by the replacement.

Manuscript proof: `thm:edge-induction`.
-/
theorem EdgeCounterexampleData.exists_full_gate_boundary_data {x y b : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : ¬ G.IsClique (edgeLeft G x y))
    (hb : b∈edgeOppositeMinus G x y) :
    ∃ T, EdgeBoundaryData G x y T b := by
  obtain ⟨u,hu⟩ := D.support_union_nonempty hA
  let R : Set V := {t | t ∈ edgeResidual G x y ∧
    t ∉ edgeSupportUnion G x y ∧ ¬ HasContact G t (edgeSupportUnion G x y)}
  obtain ⟨t,ht,hbt⟩ := D.effective b (edgeRight_attachment hb.1)
  have htR : t ∈ R := ⟨ht,fun h => hb.2 t h hbt,by
    rintro ⟨v,hv,htv⟩
    exact D.minus_support_anticomplete hG hHole hbad hb t ⟨hbt,ht⟩ v hv htv⟩
  obtain ⟨T,hT,htT⟩ := exists_region_component (G:=G) htR
  have hTM : T ⊆ edgeResidual G x y := fun _ h => (hT.subset h).1
  have hd : Disjoint (edgeSupportUnion G x y) T :=
    Set.disjoint_left.mpr (fun _ hu ht => (hT.subset ht).2.1 hu)
  have ha : Anticomplete G (edgeSupportUnion G x y) T :=
    fun v hv w hw h => (hT.subset hw).2.2 ⟨v,hv,h.symm⟩
  have hbT : HasContact G b T := ⟨t,htT,hbt⟩
  have hcomp : RegionComponent G (edgeResidual G x y \ edgeGateSet G x y) T := by
    refine ⟨hT.nonempty,?_,hT.connected,?_⟩
    · intro v hv
      exact ⟨hTM hv,fun hg => (hT.subset hv).2.2 ⟨u,hu,hg.2 u hu⟩⟩
    · intro v hv g hg hvg
      by_contra hgT
      have hgU : g ∉ edgeSupportUnion G x y := fun h => ha g h v hv hvg.symm
      have hc : HasContact G g (edgeSupportUnion G x y) := by
        by_contra hn
        exact hgT (hT.closed v hv g ⟨hg.1,hgU,hn⟩ hvg)
      exact hg.2 ⟨⟨hg.1,hgU⟩,D.local_gate_complete hG hHole hbad hb
        hTM hT.connected hd ha ⟨hg.1,hgU⟩ ⟨v,hv,hvg.symm⟩ hbT hc⟩
  exact ⟨T,⟨hcomp,hd,ha,hb,hbT⟩⟩

omit [Fintype V] in
/-- The component of a boundary datum lies in the residual. -/
theorem EdgeBoundaryData.residual {x y b : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) : T ⊆ edgeResidual G x y :=
  fun _ ht => (F.component.subset ht).1

omit [Fintype V] in
/-- The residual part of the boundary is precisely the contacting
part of K; no other component can have an edge into T. -/
theorem EdgeBoundaryData.residual_boundary {x y b z : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (hz : z ∈ edgeResidual G x y)
    (hzT : z ∉ T) (hcontact : HasContact G z T) :
    z ∈ edgeBoundaryPart G T (edgeGateSet G x y) := by
  classical
  refine ⟨?_,hcontact⟩
  by_contra hn
  obtain ⟨t,ht,hzt⟩ := hcontact
  exact hzT (F.component.closed t ht z ⟨hz,hn⟩ hzt.symm)

/-- A residual vertex outside a connector region which misses
the region and one endpoint must see the other endpoint. -/
theorem exclusive_domination_forces_left {x y a b v : V} {T : Set V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (ha : a ∈ edgeLeft G x y) (hb : b ∈ edgeLeft G y x)
    (P : InducedPath G a b) (hPT : P.interior ⊆ T)
    (hTM : T ⊆ edgeResidual G x y) (hv : v ∈ edgeResidual G x y)
    (hvT : v ∉ T) (hvMiss : ¬ HasContact G v T) (hvb : ¬ G.Adj v b) :
    G.Adj v a := by
  rcases (exclusive_connector_rule hG hHole hxy hbad hb a ha P (hPT.trans hTM)).2 v hv
      with h|⟨z,hz,hvz⟩
  · rcases P.support_endpoint_or_interior h with he|he|he
    · exact False.elim (attachment_outside_residual (edgeLeft_attachment ha) (he ▸ hv))
    · exact False.elim (attachment_outside_residual (edgeRight_attachment hb) (he ▸ hv))
    · exact False.elim (hvT (hPT he))
  · rcases P.support_endpoint_or_interior hz with he|he|he
    · exact he ▸ hvz
    · exact False.elim (hvb (he ▸ hvz))
    · exact False.elim (hvMiss ⟨z,hPT he,hvz⟩)

/-- A connected region in the residual and exclusive families,
avoided by a neutral residual vertex, cannot meet both families.
The terminal connector selects its endpoints in the families and
has residual interior. Domination alone gives the contradiction.

Manuscript statement: `lem:neutral-region`.
-/
theorem neutral_missed_region_disjoint_side {x y v : V} {T : Set V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hT : T ⊆ edgeResidual G x y ∪ (edgeLeft G x y ∪ edgeLeft G y x))
    (hTc : CutConnected G T)
    (hv : v ∈ edgeResidual G x y)
    (hvA : ¬ HasContact G v (edgeLeft G x y))
    (hvB : ¬ HasContact G v (edgeLeft G y x))
    (hvT : v ∉ T) (hvMiss : ¬ HasContact G v T) :
    Disjoint T (edgeLeft G x y) ∨ Disjoint T (edgeLeft G y x) := by
  classical
  by_cases hA : (T ∩ edgeLeft G x y).Nonempty
  · right
    apply Set.disjoint_left.mpr
    intro b hb hbB
    obtain ⟨a,ha,b',hb',Q,hQI⟩ := connected_region_connector hTc
      (edge_exclusive_disjoint (G:=G) x y) hA ⟨b,hb,hbB⟩
    have hQ : Q.interior ⊆ T ∩ edgeResidual G x y := by
      intro z hz
      have h := hQI hz
      exact ⟨h.1,(hT h.1).resolve_right h.2⟩
    exact hvA ⟨a,ha,exclusive_domination_forces_left hG hHole hxy hbad ha hb'
      Q hQ (fun _ h => h.2) hv (fun h => hvT h.1)
      (fun ⟨z,hz,hvz⟩ => hvMiss ⟨z,hz.1,hvz⟩)
      (fun h => hvB ⟨b',hb',h⟩)⟩
  · exact Or.inl (Set.disjoint_left.mpr (fun z hz ha => hA ⟨z,hz,ha⟩))

/-- The residual-only contact form of the missed-region obstruction.
Adjoin a contacting attachment from each side to reduce to the
terminal-inclusive form.

Manuscript statement: `lem:neutral-region`.
-/
theorem neutral_missed_region_misses_side {x y v : V} {T : Set V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hTM : T ⊆ edgeResidual G x y) (hTc : CutConnected G T)
    (hv : v ∈ edgeResidual G x y)
    (hvA : ¬ HasContact G v (edgeLeft G x y))
    (hvB : ¬ HasContact G v (edgeLeft G y x))
    (hvT : v ∉ T) (hvMiss : ¬ HasContact G v T) :
    Anticomplete G (edgeLeft G x y) T ∨ Anticomplete G (edgeLeft G y x) T := by
  classical
  by_cases hA : Anticomplete G (edgeLeft G x y) T
  · exact Or.inl hA
  · right
    intro b hb z hz hbz
    have hcontact : ∃ a ∈ edgeLeft G x y, HasContact G a T := by
      by_contra hn
      exact hA (fun a ha w hw haw => hn ⟨a,ha,w,hw,haw⟩)
    obtain ⟨a,ha,haT⟩ := hcontact
    let W := insert a (insert b T)
    have hW : CutConnected G W :=
      (hTc.insert_contact (show HasContact G b T from ⟨z,hz,hbz⟩)).insert_contact
        (by obtain ⟨w,hw,haw⟩ := haT; exact ⟨w,Or.inr hw,haw⟩)
    have hsub : W ⊆ edgeResidual G x y ∪ (edgeLeft G x y ∪ edgeLeft G y x) := by
      rintro w (he|(he|hw))
      · exact Or.inr (Or.inl (he.symm ▸ ha))
      · exact Or.inr (Or.inr (he.symm ▸ hb))
      · exact Or.inl (hTM hw)
    have hvW : v ∉ W := by
      rintro (he|(he|hw))
      · exact attachment_outside_residual (edgeLeft_attachment ha) (he ▸ hv)
      · exact attachment_outside_residual (edgeRight_attachment hb) (he ▸ hv)
      · exact hvT hw
    have hvMissW : ¬ HasContact G v W := by
      rintro ⟨w,(he|(he|hw)),hvw⟩
      · exact hvA ⟨a,ha,he ▸ hvw⟩
      · exact hvB ⟨b,hb,he ▸ hvw⟩
      · exact hvMiss ⟨w,hw,hvw⟩
    rcases neutral_missed_region_disjoint_side hG hHole hxy hbad hsub hW
        hv hvA hvB hvW hvMissW with h|h
    · exact Set.disjoint_left.mp h (show a ∈ W from Or.inl rfl) ha
    · exact Set.disjoint_left.mp h (show b ∈ W from Or.inr (Or.inl rfl)) hb

/-- All left boundary attachments are roots, complete to U.

Manuscript proof: `lem:retained-U`.
-/
theorem EdgeBoundaryData.left_complete_union {x y b a : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (ha : a ∈ edgeBoundaryPart G T (edgeLeft G x y)) :
    a ∈ edgeRoots G x y ∧ ∀ u ∈ edgeSupportUnion G x y, G.Adj a u := by
  have har : a ∈ edgeRoots G x y := by
    refine ⟨ha.1,?_⟩
    intro ha₀
    obtain ⟨t,ht,hat⟩ := ha.2
    exact Set.disjoint_left.mp F.unionDisjoint
      (edgeSupport_subset_union ha₀ ⟨hat,F.residual ht⟩) ht
  obtain ⟨P,hP⟩ := exists_inducedPath_through F.component.connected ha.2 F.contact
  refine ⟨har,?_⟩
  intro u hu
  exact (exclusive_domination_forces_left hG hHole D.edge hbad ha.1 F.minus.1
    P hP F.residual hu.1 (fun h => Set.disjoint_left.mp F.unionDisjoint hu h)
    (fun ⟨t,ht,had⟩ => F.unionAnticomplete u hu t ht had)
    (fun h => F.minus.2 u hu h.symm)).symm

/-- Every vertex of the boundary set `edgeBoundaryL` is complete to the support union.

Manuscript proof: `lem:retained-U`.
-/
theorem EdgeBoundaryData.L_complete_union {x y b : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    {z : V} (hz : z ∈ edgeBoundaryL G x y T) :
    ∀ u ∈ edgeSupportUnion G x y, G.Adj z u := by
  rcases hz with (hk|ha)|hp
  · exact hk.1.2
  · exact (F.left_complete_union D hG hHole hbad ha).2
  · exact hp.1.2

end EvenHoleFreeGraphs
