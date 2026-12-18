module

public import EvenHoleFreeGraphs.Edge.UniversalResidual
public import EvenHoleFreeGraphs.Connectors.DirectSupportJoin

/-! Support calculus for a nonclique exclusive side.
The fixed-tail context is exactly the one already used for hats;
uniformity on the opposite side is a three-edge parity argument. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The nonuniversal members of the left exclusive family. -/
def edgeNonuniversal (G : SimpleGraph V) (x y : V) : Set V :=
  nonuniversalFamily G (edgeLeft G x y)

/-- The left exclusive vertices that are universal in the left family. -/
def edgeRoots (G : SimpleGraph V) (x y : V) : Set V :=
  edgeLeft G x y \ edgeNonuniversal G x y

/-- The residual vertices with a contact in the nonuniversal left family. -/
def edgeSupportUnion (G : SimpleGraph V) (x y : V) : Set V :=
  {m | m ∈ edgeResidual G x y ∧ HasContact G m (edgeNonuniversal G x y)}

/-- Right exclusive vertices complete to the support union. -/
def edgeOppositePlus (G : SimpleGraph V) (x y : V) : Set V :=
  {b | b ∈ edgeLeft G y x ∧ ∀ u ∈ edgeSupportUnion G x y, G.Adj b u}

/-- Right exclusive vertices anticomplete to the support union. -/
def edgeOppositeMinus (G : SimpleGraph V) (x y : V) : Set V :=
  {b | b ∈ edgeLeft G y x ∧ ∀ u ∈ edgeSupportUnion G x y, ¬ G.Adj b u}

/-- If the left family is not a clique, it contains a nonadjacent pair of nonuniversal vertices. -/
theorem edgeNonuniversal_pair {x y : V} (hA : ¬ G.IsClique (edgeLeft G x y)) :
    ∃ a ∈ edgeNonuniversal G x y, ∃ a'∈edgeNonuniversal G x y,
      a≠a' ∧ ¬ G.Adj a a' := by
  classical
  by_contra hn
  apply hA
  intro a ha a' ha' hne
  by_contra hno
  exact hn ⟨a,⟨ha,a',ha',hne,hno⟩,a',
    ⟨ha',a,ha,hne.symm,fun h => hno h.symm⟩,hne,hno⟩

omit [Fintype V] in
/-- The support of a nonuniversal left vertex lies in the support union. -/
theorem edgeSupport_subset_union {x y a : V}
    (ha : a ∈ edgeNonuniversal G x y) :
    supportIn G (edgeResidual G x y) a ⊆ edgeSupportUnion G x y :=
  fun _ h => ⟨h.2,a,ha,h.1.symm⟩

/-- Effectiveness gives a nonempty support union on a nonclique side. -/
theorem EdgeCounterexampleData.support_union_nonempty {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hA : ¬ G.IsClique (edgeLeft G x y)) :
    (edgeSupportUnion G x y).Nonempty := by
  obtain ⟨a,ha,_,_,_,_⟩ := edgeNonuniversal_pair hA
  obtain ⟨u,hu,hau⟩ := D.effective a (edgeLeft_attachment ha.1)
  exact ⟨u,edgeSupport_subset_union ha ⟨hau,hu⟩⟩

/-- An opposite attachment seeing U is complete to U. The two-edge
connector through its contact is shortest, so the gate of gate
activation is the attachment itself.
-/
theorem EdgeCounterexampleData.opposite_uniform {x y b : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hb : b ∈ edgeLeft G y x) :
    ∀ u ∈ edgeSupportUnion G x y, G.Adj b u →
      ∀ v ∈ edgeSupportUnion G x y, G.Adj b v := by
  intro u hu hbu v hv
  obtain ⟨a,ha,hua⟩ := hu.2
  let H := (D.fixedTail hG hHole hbad hb).restrict
    (show edgeNonuniversal G x y ⊆ edgeLeft G x y from fun _ h => h.1)
  obtain ⟨P,hPL,hPI⟩ := exists_two_edge_path hua.symm hbu.symm
    (H.refDistinct a ha) (H.refMisses a ha)
  have hall := H.gate_incidence_of_activation (squareFree_of_evenHoleFree hG) Set.Subset.rfl
    (nonuniversalFamily_connected (squareFree_of_evenHoleFree hG))
    (fun c hc => D.effective c (edgeLeft_attachment hc.1))
    (fun _ hc => nonuniversalFamily_partner hc) (fun _ _ _ hw => hw.2) ha P
    (by rw [hPI]; rintro z rfl; exact hu.1)
    (fun c hc Q _ => hPL ▸ Q.two_le_length (H.refDistinct c hc) (H.refMisses c hc))
  obtain ⟨c,hc,hvc⟩ := hv.2
  have h := (hall c hc v ⟨hvc.symm,hv.1⟩ 2 le_rfl (by omega)).2.2 rfl
  rw [show P.vertexAt 2 = b by rw [← hPL]; exact P.vertexAt_last] at h
  exact h.symm

/-- Manuscript statement: `lem:uniform-U`.
-/
theorem EdgeCounterexampleData.opposite_cases {x y b : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hb : b ∈ edgeLeft G y x) :
    b ∈ edgeOppositePlus G x y ∨ b ∈ edgeOppositeMinus G x y := by
  classical
  by_cases h : HasContact G b (edgeSupportUnion G x y)
  · obtain ⟨u,hu,hbu⟩ := h
    exact Or.inl ⟨hb,D.opposite_uniform hG hHole hbad hb u hu hbu⟩
  · exact Or.inr ⟨hb,fun u hu hbu => h ⟨u,hu,hbu⟩⟩

/-- Manuscript statement: `lem:uniform-U`.
-/
theorem EdgeCounterexampleData.minus_support_anticomplete {x y b : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hb : b ∈ edgeOppositeMinus G x y) :
    Anticomplete G (supportIn G (edgeResidual G x y) b) (edgeSupportUnion G x y) := by
  intro u hu v hv huv
  obtain ⟨a,ha,hva⟩ := hv.2
  have hua : ¬ G.Adj u a := fun h => hb.2 u ⟨hu.2,a,ha,h⟩ hu.1
  have eq := edgeResidual_symm (G:=G) x y
  exact hb.2 v hv (exclusive_neighbor_preserved hG hHole D.edge.symm
    (fun m hm => hbad m (eq.symm ▸ hm)) (eq ▸ hu.2) (eq ▸ hv.1)
    ha.1 hb.1 hu.1.symm huv hva hua).symm

end EvenHoleFreeGraphs
