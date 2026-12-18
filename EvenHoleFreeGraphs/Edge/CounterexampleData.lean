module

public import EvenHoleFreeGraphs.Induction.CounterexampleReductions
public import EvenHoleFreeGraphs.Induction.DeletionWitness
public import EvenHoleFreeGraphs.Connectors.ConnectorContext
public import EvenHoleFreeGraphs.Core.ClosingPathParity

/-! The three attachment classes of a protected edge, and the
common support and exclusive-connector rules.
No protected-hole classification is imported. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The residual of the edge `xy`: the antineighbourhood of `{x,y}`. -/
def edgeResidual (G : SimpleGraph V) (x y : V) : Set V :=
  antineighborhood G ({x,y} : Set V)

/-- The left exclusive family: vertices outside `{x,y}` adjacent to `x` and not to `y`. -/
def edgeLeft (G : SimpleGraph V) (x y : V) : Set V :=
  {a | a∉({x,y} : Set V) ∧ G.Adj a x ∧ ¬ G.Adj a y}

/-- The common family: vertices outside `{x,y}` adjacent to both `x` and `y`. -/
def edgeCommon (G : SimpleGraph V) (x y : V) : Set V :=
  {c | c∉({x,y} : Set V) ∧ G.Adj c x ∧ G.Adj c y}

omit [Fintype V] in
/-- The residual is symmetric in `x` and `y`. -/
theorem edgeResidual_symm (x y : V) :
    edgeResidual G x y=edgeResidual G y x := by
  ext m
  simp [edgeResidual,Set.pair_comm]

omit [Fintype V] in
/-- A residual vertex differs from `x` and `y` and misses both. -/
theorem edgeResidual_data {x y m : V} (hm : m∈edgeResidual G x y) :
    m≠x ∧ m≠y ∧ ¬ G.Adj m x ∧ ¬ G.Adj m y :=
  ⟨fun h => hm.1 (Or.inl h),fun h => hm.1 (Or.inr h),
    hm.2 x (Or.inl rfl),hm.2 y (Or.inr rfl)⟩

omit [Fintype V] in
/-- A vertex that differs from `x` and `y` and misses both lies in the residual. -/
theorem edgeResidual_of_data {x y m : V}
    (hx : m≠x) (hy : m≠y) (hax : ¬ G.Adj m x) (hay : ¬ G.Adj m y) :
    m∈edgeResidual G x y := by
  refine ⟨fun h => h.elim hx hy,?_⟩
  rintro z (h|h)
  · exact h.symm ▸ hax
  · exact h.symm ▸ hay

omit [Fintype V] in
/-- A left vertex is an attachment of `{x,y}`, witnessed by `x`. -/
theorem edgeLeft_attachment {x y a : V} (ha : a∈edgeLeft G x y) :
    a∈attachments G ({x,y} : Set V) :=
  ⟨ha.1,x,Or.inl rfl,ha.2.1⟩

omit [Fintype V] in
/-- A vertex of the right family `edgeLeft y x` is an attachment of `{x,y}`, witnessed by `y`. -/
theorem edgeRight_attachment {x y a : V} (ha : a∈edgeLeft G y x) :
    a∈attachments G ({x,y} : Set V) :=
  ⟨fun h => ha.1 (h.elim Or.inr Or.inl),y,Or.inr rfl,ha.2.1⟩

omit [Fintype V] in
/-- A common vertex is an attachment of `{x,y}`, witnessed by `x`. -/
theorem edgeCommon_attachment {x y a : V} (ha : a∈edgeCommon G x y) :
    a∈attachments G ({x,y} : Set V) :=
  ⟨ha.1,x,Or.inl rfl,ha.2.1⟩

omit [Fintype V] in
/-- Every attachment of `{x,y}` is in the left, right or common family. -/
theorem edge_attachment_cases {x y a : V} (ha : a∈attachments G ({x,y} : Set V)) :
    a∈edgeLeft G x y ∨ a∈edgeLeft G y x ∨ a∈edgeCommon G x y := by
  classical
  obtain ⟨haQ,q,hq,haq⟩ := ha
  by_cases hx : G.Adj a x
  · by_cases hy : G.Adj a y
    · exact Or.inr (Or.inr ⟨haQ,hx,hy⟩)
    · exact Or.inl ⟨haQ,hx,hy⟩
  · have hy : G.Adj a y := by
      rcases hq with h|h
      · exact False.elim (hx (h ▸ haq))
      · exact h ▸ haq
    exact Or.inr (Or.inl ⟨fun h => haQ (h.elim Or.inr Or.inl),hy,hx⟩)

/-- A vertex outside `{x,y}` is residual, left, right or common. -/
theorem edge_exterior_cases {x y z : V} (hz : z∉({x,y} : Set V)) :
    z∈edgeResidual G x y ∨ z∈edgeLeft G x y ∨
      z∈edgeLeft G y x ∨ z∈edgeCommon G x y := by
  classical
  by_cases h : ∃ q∈({x,y} : Set V), G.Adj z q
  · exact Or.inr (edge_attachment_cases ⟨hz,h⟩)
  · exact Or.inl ⟨hz,fun q hq hqz => h ⟨q,hq,hqz⟩⟩

omit [Fintype V] in
/-- The two exclusive families are anticomplete, by square-freeness across the edge `xy`. -/
theorem edge_exclusive_anticomplete {x y : V} (hG : SquareFree G) (hxy : G.Adj x y) :
    Anticomplete G (edgeLeft G x y) (edgeLeft G y x) := by
  intro a ha b hb hab
  exact hG a x y b (fun he => ha.1 (Or.inr he))
    (fun he => hb.1 (Or.inr he.symm)) ha.2.1 hxy hb.2.1.symm hab.symm
    ha.2.2 (fun h => hb.2.2 h.symm)

omit [Fintype V] in
/-- The two exclusive families are disjoint. -/
theorem edge_exclusive_disjoint (x y : V) :
    Disjoint (edgeLeft G x y) (edgeLeft G y x) :=
  Set.disjoint_left.mpr (fun _ ha hb => ha.2.2 hb.2.1)

omit [Fintype V] in
/-- Shared protector and residual contact force adjacency.

Manuscript statement: `obs:shared-protector`.
-/
theorem shared_protector_adj {x y m a b q : V}
    (hG : SquareFree G) (hm : m∈edgeResidual G x y)
    (hq : q∈({x,y} : Set V)) (hne : a≠b)
    (haq : G.Adj a q) (hbq : G.Adj b q) (ham : G.Adj a m) (hbm : G.Adj b m) :
    G.Adj a b := by
  classical
  by_contra hn
  exact hG a q b m hne (fun h => hm.1 (h ▸ hq))
    haq hbq.symm hbm ham.symm hn (fun h => hm.2 q hq h.symm)

omit [Fintype V] in
/-- No residual vertex is the centre of a claw whose leaves are attachments of `{x,y}`. -/
theorem edge_no_attachment_claw {x y : V} (hG : SquareFree G) :
    ∀ m∈edgeResidual G x y, ∀ a∈attachments G ({x,y} : Set V),
      ∀ b∈attachments G ({x,y} : Set V), ∀ c∈attachments G ({x,y} : Set V),
        ¬ ClawAt G m a b c := by
  intro m hm a ha b hb c hc hcl
  obtain ⟨hab,hac,hbc,hma,hmb,hmc,hnab,hnac,hnbc⟩ := hcl
  obtain ⟨_,p,hp,hap⟩ := ha
  obtain ⟨_,q,hq,hbq⟩ := hb
  obtain ⟨_,r,hr,hcr⟩ := hc
  have he : p=q ∨ p=r ∨ q=r := by
    rcases hp with h|h <;> rcases hq with h'|h' <;> rcases hr with h''|h'' <;>
      simp_all
  rcases he with he|he|he
  · exact hnab (shared_protector_adj hG hm hp hab hap (he.symm ▸ hbq) hma.symm hmb.symm)
  · exact hnac (shared_protector_adj hG hm hp hac hap (he.symm ▸ hcr) hma.symm hmc.symm)
  · exact hnbc (shared_protector_adj hG hm hq hbc hbq (he.symm ▸ hcr) hmb.symm hmc.symm)

/-- If the x-only side is empty, deleting x and protecting y
retains every residual neighbourhood. -/
theorem edge_left_nonempty {x y : V} (hxy : G.Adj x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hnd : (edgeResidual G x y).Nonempty)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m) :
    (edgeLeft G x y).Nonempty := by
  classical
  by_contra hn
  have hcover : ∀ a ∈ attachments G ({x,y} : Set V),
      a ∉ antineighborhood G ({y} : Set V) := by
    intro a ha hm
    rcases edge_attachment_cases ha with hl | hr | hc
    · exact hn ⟨a,hl⟩
    · exact hm.2 y rfl hr.2.1
    · exact hm.2 y rfl hc.2.2
  obtain ⟨m,hm⟩ := hnd
  exact no_safe_protecting_set (H := {x,y}) (Q := {y})
    hG hsmall (Or.inr ⟨by simp,by simp⟩) hbad
    ⟨x,Or.inl rfl,hxy.ne⟩ hcover
    ⟨m,hm,⟨fun h => hm.1 (Or.inr h),fun t ht => hm.2 t (Or.inr ht)⟩⟩

/-- Hypotheses of an edge counterexample for the edge `xy`: the residual is nonempty and cut-connected, attachments are effective and properly supported, and both exclusive families are nonempty. -/
structure EdgeCounterexampleData (G : SimpleGraph V) (x y : V) : Prop where
  edge : G.Adj x y
  nonempty : (edgeResidual G x y).Nonempty
  connected : CutConnected G (edgeResidual G x y)
  effective : EffectiveAttachments G ({x,y} : Set V)
  properSupport : ∀ a∈attachments G ({x,y} : Set V),
    ∃ m∈edgeResidual G x y, ¬ G.Adj a m
  leftNonempty : (edgeLeft G x y).Nonempty
  rightNonempty : (edgeLeft G y x).Nonempty

omit [Fintype V] in
/-- The counterexample data with the roles of `x` and `y` exchanged. -/
theorem EdgeCounterexampleData.symm_data {x y : V}
    (D : EdgeCounterexampleData G x y) : EdgeCounterexampleData G y x := by
  have he := edgeResidual_symm (G:=G) x y
  have hQ : ({x,y} : Set V)=({y,x} : Set V) := Set.pair_comm _ _
  refine ⟨D.edge.symm,he ▸ D.nonempty,he ▸ D.connected,?_,?_,
    D.rightNonempty,D.leftNonempty⟩
  · exact hQ ▸ D.effective
  · intro a ha
    obtain ⟨m,hm,had⟩ := D.properSupport a (hQ.symm ▸ ha)
    exact ⟨m,he ▸ hm,had⟩

/-- Builds the edge counterexample data from a bad edge with nonempty residual, under the smaller-order hypotheses. -/
theorem edgeCounterexampleData_of_counterexample {x y : V} (hxy : G.Adj x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hnd : (edgeResidual G x y).Nonempty)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m) :
    EdgeCounterexampleData G x y := by
  have hQ : IsHole G ({x, y} : Set V) ∨ (G.IsClique ({x, y} : Set V) ∧ ({x, y} : Set V).ncard ≤ 2) :=
    Or.inr (adjacent_pair_protector hxy)
  refine ⟨hxy,hnd,connected_of_protected_counterexample hG hsmall hQ hbad,
    effective_of_protected_counterexample hG hsmall hQ hnd hbad,?_,
    edge_left_nonempty hxy hG hsmall hnd hbad,?_⟩
  · intro a ha
    exact exists_missed_residual_of_no_attachment_claw hG hsmall hQ
      ⟨x,Or.inl rfl⟩ (adjacent_pair_connected hxy) hnd hbad
      (edge_no_attachment_claw (squareFree_of_evenHoleFree hG)) ha
  · apply edge_left_nonempty hxy.symm hG hsmall
    · simpa only [← edgeResidual_symm (G := G) x y] using hnd
    · simpa only [← edgeResidual_symm (G := G) x y] using hbad

omit [Fintype V] in
/-- Opposite exclusive endpoints have an induced three-edge
closure along the protected edge. -/
theorem exclusive_closing_path {x y a b : V} (hG : EvenHoleFree G)
    (hxy : G.Adj x y) (ha : a∈edgeLeft G x y) (hb : b∈edgeLeft G y x) :
    ∃ P : InducedPath G a b, P.length=3 ∧ P.interior=({x,y} : Set V) := by
  exact exists_three_edge_path ha.2.1 hxy hb.2.1.symm
    (fun he => hb.2.2 (he ▸ ha.2.1)) ha.2.2 (fun h => hb.2.2 h.symm)
    (edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) hxy a ha b hb)

/-- The actual exclusive connector rule, using the current-order
hole assertion to obtain domination.

Manuscript statement: `lem:exclusive`.
-/
theorem exclusive_connector_rule {x y : V} (hG : EvenHoleFree G)
    (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    {b : V} (hb : b∈edgeLeft G y x) :
    ConnectorRule G (edgeLeft G x y) (edgeResidual G x y) b 0 := by
  intro a ha P hP
  have hne : a≠b := fun he => hb.2.2 (he ▸ ha.2.1)
  have hno := edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) hxy a ha b hb
  have hp := P.two_le_length hne hno
  obtain ⟨Q,hQL,hQI⟩ := exclusive_closing_path hG hxy ha hb
  have hdis : Disjoint P.interior Q.interior := by
    rw [hQI]
    exact Set.disjoint_left.mpr (fun _ h h' => (hP h).1 h')
  have hanti : Anticomplete G P.interior Q.interior := by
    rw [hQI]
    exact fun z hz t ht => (hP hz).2 t ht
  have hpar := two_paths_opposite_parity hG P Q hp (by omega) hdis hanti
  refine ⟨by omega,?_⟩
  intro m hm
  classical
  by_contra hn
  let T := P.support∪Q.interior
  have hT : IsHole G T := ⟨_,two_paths_hole_exact P Q hp (by omega) hdis hanti⟩
  have hmT : m∈antineighborhood G T := by
    constructor
    · rintro (h|h)
      · exact hn (Or.inl h)
      · exact hm.1 (hQI ▸ h)
    · intro t ht hmt
      rcases ht with ht|ht
      · exact hn (Or.inr ⟨t,ht,hmt⟩)
      · exact hm.2 t (hQI ▸ ht) hmt
  obtain ⟨w,hw,hgood⟩ := hHole T hT ⟨m,hmT⟩
  have hsub : ({x,y} : Set V)⊆T := fun _ h => Or.inr (hQI.symm ▸ h)
  exact hbad w ⟨fun h => hw.1 (hsub h),fun t ht => hw.2 t (hsub ht)⟩ hgood

/-- Domination by an exclusive connector of length two, with no
path object left in the conclusion. -/
theorem exclusive_two_edge_dominates {x y a b u : V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (ha : a ∈ edgeLeft G x y) (hb : b ∈ edgeLeft G y x)
    (hu : u ∈ edgeResidual G x y) (hau : G.Adj a u) (hub : G.Adj u b) :
    ∀ m ∈ edgeResidual G x y, m=u ∨ G.Adj m a ∨ G.Adj m u ∨ G.Adj m b := by
  have hne : a≠b := fun h => hb.2.2 (h ▸ ha.2.1)
  have hno := edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) hxy a ha b hb
  obtain ⟨P,_,hPI⟩ := exists_two_edge_path hau hub hne hno
  have hPM : P.interior ⊆ edgeResidual G x y := by
    rw [hPI]
    intro z hz
    exact (show z=u from hz).symm ▸ hu
  intro m hm
  rcases (exclusive_connector_rule hG hHole hxy hbad hb a ha P hPM).2 m hm with h|⟨z,hz,hmz⟩
  · rcases P.support_endpoint_or_interior h with he|he|he
    · exact False.elim (attachment_outside_residual (edgeLeft_attachment ha) (he ▸ hm))
    · exact False.elim (attachment_outside_residual (edgeRight_attachment hb) (he ▸ hm))
    · rw [hPI] at he
      exact Or.inl he
  · rcases P.support_endpoint_or_interior hz with he|he|he
    · exact Or.inr (Or.inl (he ▸ hmz))
    · exact Or.inr (Or.inr (Or.inr (he ▸ hmz)))
    · rw [hPI] at he
      exact Or.inr (Or.inr (Or.inl ((show z=u from he) ▸ hmz)))

/-- The fixed-tail context for an exclusive endpoint `b`, with tail `x`. -/
theorem EdgeCounterexampleData.fixedTail {x y : V} (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    {b : V} (hb : b∈edgeLeft G y x) :
    FixedTailContext G (edgeLeft G x y) (edgeResidual G x y) b x 0 := by
  refine ⟨fun a ha => attachment_outside_residual (edgeLeft_attachment ha),
    attachment_outside_residual (edgeRight_attachment hb),?_,
    fun a ha => edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) D.edge a ha b hb,
    fun h => h.1 (Or.inl rfl),fun he => hb.1 (Or.inr he.symm),
    fun a ha => ha.2.1,fun m hm h => (edgeResidual_data hm).2.2.1 h.symm,
    fun h => hb.2.2 h.symm,exclusive_connector_rule hG hHole D.edge hbad hb⟩
  intro a ha he
  exact hb.2.2 (he ▸ ha.2.1)

end EvenHoleFreeGraphs
