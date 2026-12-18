module

public import EvenHoleFreeGraphs.Edge.CounterexampleData
public import EvenHoleFreeGraphs.Core.ResidualComponents

/-! The component-contact reductions.
A single localized edge-protection argument handles the two
exclusive classes and both sides of a common attachment. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A component of the residual with the support of c removed. -/
abbrev SupportComponent (G : SimpleGraph V) (M : Set V)
    (c : V) (D : Set V) : Prop :=
  RegionComponent G (M \ supportIn G M c) D

omit [Fintype V] in
/-- A vertex of `M` not adjacent to `c` lies in a support component of `M` relative to `c`. -/
theorem exists_support_component {M : Set V} {c m : V}
    (hm : m∈M) (hmc : ¬ G.Adj c m) :
    ∃ D, SupportComponent G M c D ∧ m∈D :=
  exists_region_component (G:=G) (show m ∈ M \ supportIn G M c from
    ⟨hm,fun h => hmc h.1⟩)

omit [Fintype V] in
/-- A vertex of a support component misses the centre `c`. -/
theorem SupportComponent.misses_center {M D : Set V} {c : V}
    (E : SupportComponent G M c D) {t : V} (ht : t∈D) :
    ¬ G.Adj c t := fun h => (E.subset ht).2 ⟨h,(E.subset ht).1⟩

omit [Fintype V] in
/-- A vertex of `M` outside a support component that contacts it is adjacent to `c`. -/
theorem SupportComponent.external_residual_sees_center {M D : Set V} {c t : V}
    (E : SupportComponent G M c D)
    (ht : t∈M) (htD : t∉D) (hcontact : HasContact G t D) :
    G.Adj c t := by
  classical
  by_contra hn
  obtain ⟨u,hu,htu⟩ := hcontact
  exact htD (E.closed u hu t ⟨ht,fun h => hn h.1⟩ htu.symm)

/-- If all B-neighbours of a component see c, then protecting xc
in its closed neighbourhood gives a contradiction. Here c is
any attachment seeing x, whether exclusive or common. -/
theorem support_component_clean_opposite {x y c : V} {D : Set V}
    (hxy : G.Adj x y) (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c∈attachments G ({x,y} : Set V)) (hcx : G.Adj c x)
    (E : SupportComponent G (edgeResidual G x y) c D) :
    ∃ b∈edgeLeft G y x, ¬ G.Adj c b ∧ HasContact G b D := by
  classical
  by_contra hn
  have hDM : D⊆edgeResidual G x y := fun _ h => (E.subset h).1
  have hD : D⊆antineighborhood G ({x,c} : Set V) := by
    intro m hm
    have hmM := hDM hm
    refine ⟨?_,?_⟩
    · rintro (he|he)
      · exact (edgeResidual_data hmM).1 he
      · exact attachment_outside_residual hc (he ▸ hmM)
    · rintro t (he|he)
      · exact he.symm ▸ (edgeResidual_data hmM).2.2.1
      · exact he.symm ▸ (fun h => E.misses_center hm h.symm)
  have hboundary (t : V) (htD : t∉D) (htc : HasContact G t D) :
      t∈({x,c} : Set V) ∨ HasContact G t ({x,c} : Set V) := by
    obtain ⟨m,hm,htm⟩ := id htc
    have hmM := hDM hm
    have htQ : t∉({x,y} : Set V) := fun h => hmM.2 t h htm.symm
    rcases edge_exterior_cases htQ with htM|htA|htB|htC
    · exact Or.inr ⟨c,Or.inr rfl,(E.external_residual_sees_center htM htD htc).symm⟩
    · exact Or.inr ⟨x,Or.inl rfl,htA.2.1⟩
    · have hcb : G.Adj c t := by
        by_contra h
        exact hn ⟨t,htB,h,htc⟩
      exact Or.inr ⟨c,Or.inr rfl,hcb.symm⟩
    · exact Or.inr ⟨x,Or.inl rfl,htC.2.1⟩
  have hyQ : y∉({x,c} : Set V) := by
    rintro (he|he)
    · exact hxy.ne.symm he
    · exact hc.1 (Or.inr he.symm)
  have hyD : y∉D := fun h => (hDM h).1 (Or.inr rfl)
  have hyN : ¬ HasContact G y D := by
    rintro ⟨m,hm,hym⟩
    exact (edgeResidual_data (hDM hm)).2.2.2 hym.symm
  obtain ⟨v,hv,hgood⟩ := exists_bisimplicial_of_local_clique hG hsmall
    (adjacent_pair_protector hcx.symm).1 (adjacent_pair_protector hcx.symm).2
    E.nonempty hD hboundary ⟨y,hyQ,hyD,hyN⟩
  exact hbad v (hDM hv) hgood

/-- The component contact lemma for an exclusive attachment.

Manuscript statement: `lem:component-contacts`.
-/
theorem EdgeCounterexampleData.exclusive_component_contact {x y c : V} {D : Set V}
    (D₀ : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c∈edgeLeft G x y)
    (E : SupportComponent G (edgeResidual G x y) c D) :
    ∃ b∈edgeLeft G y x, HasContact G b D := by
  obtain ⟨b,hb,_,hcontact⟩ := support_component_clean_opposite D₀.edge hG hsmall
    hbad (edgeLeft_attachment hc) hc.2.1 E
  exact ⟨b,hb,hcontact⟩

/-- For a common attachment both exclusive sides supply a clean
contact in every component outside its support.

Manuscript statement: `lem:component-contacts`.
-/
theorem EdgeCounterexampleData.common_component_contacts {x y c : V} {D : Set V}
    (D₀ : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c∈edgeCommon G x y)
    (E : SupportComponent G (edgeResidual G x y) c D) :
    (∃ a∈edgeLeft G x y, ¬ G.Adj c a ∧ HasContact G a D) ∧
      (∃ b∈edgeLeft G y x, ¬ G.Adj c b ∧ HasContact G b D) := by
  have he := edgeResidual_symm (G := G) x y
  have E' : SupportComponent G (edgeResidual G y x) c D := he ▸ E
  have hc' : c∈attachments G ({y,x} : Set V) :=
    ⟨fun h => hc.1 (h.elim Or.inr Or.inl),y,Or.inl rfl,hc.2.2⟩
  exact ⟨support_component_clean_opposite D₀.edge.symm hG hsmall
      (fun m hm => hbad m (he.symm ▸ hm)) hc' hc.2.2 E',
    support_component_clean_opposite D₀.edge hG hsmall
      hbad (edgeCommon_attachment hc) hc.2.1 E⟩

/-- A clean exclusive connector, ready for the common-support
interval argument. -/
theorem EdgeCounterexampleData.exists_clean_connector {x y c : V} {D : Set V}
    (D₀ : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c∈edgeCommon G x y)
    (E : SupportComponent G (edgeResidual G x y) c D) :
    ∃ a∈edgeLeft G x y, ∃ b∈edgeLeft G y x,
      ¬ G.Adj c a ∧ ¬ G.Adj c b ∧
        ∃ P : InducedPath G a b, P.interior⊆D := by
  obtain ⟨⟨a,ha,hca,haD⟩,⟨b,hb,hcb,hbD⟩⟩ :=
    D₀.common_component_contacts hG hsmall hbad hc E
  obtain ⟨P,hP⟩ := exists_inducedPath_through E.connected haD hbD
  exact ⟨a,ha,b,hb,hca,hcb,P,hP⟩

end EvenHoleFreeGraphs
