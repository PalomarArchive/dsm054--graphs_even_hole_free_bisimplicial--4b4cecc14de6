module

public import EvenHoleFreeGraphs.Edge.NoncliqueSupport
public import EvenHoleFreeGraphs.Edge.ComponentContacts

/-! The all-positive opposite-side case.
The fixed nonadjacent pair b,f forces U to be a clique.
The same length-two domination lemma makes common supports complete to U. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- An M-vertex missed by an opposite-plus attachment lies
outside U and is complete to U.

Manuscript proof: `lem:plus-claws`.
-/
theorem outside_plus_support_complete {x y b f : V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hb : b ∈ edgeOppositePlus G x y)
    (hf : f ∈ edgeResidual G x y) (hbf : ¬ G.Adj b f) :
    f ∉ edgeSupportUnion G x y ∧ ∀ u ∈ edgeSupportUnion G x y, G.Adj f u := by
  have hfU : f ∉ edgeSupportUnion G x y := fun h => hbf (hb.2 f h)
  refine ⟨hfU,?_⟩
  intro u hu
  obtain ⟨a,ha,hua⟩ := hu.2
  have hfa : ¬ G.Adj f a := fun h => hfU ⟨hf,a,ha,h⟩
  have hdom := exclusive_two_edge_dominates hG hHole hxy hbad ha.1 hb.1
    hu.1 hua.symm (hb.2 u hu).symm f hf
  rcases hdom with he|h|h|h
  · exact False.elim (hfU (he.symm ▸ hu))
  · exact False.elim (hfa h)
  · exact h
  · exact False.elim (hbf h.symm)

/-- Fixed partner of one opposite-plus attachment `b`: a residual vertex
`f` outside the support union, nonadjacent to `b`, complete to the union,
which is then a clique. Uses only `b ∈ B+`, not all of B+.

Manuscript statement: `lem:plus-claws`.
-/
theorem EdgeCounterexampleData.plus_fixed_partner {x y b : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hb : b ∈ edgeLeft G y x) (hp : b ∈ edgeOppositePlus G x y) :
    ∃ f ∈ edgeResidual G x y, f ∉ edgeSupportUnion G x y ∧ ¬ G.Adj b f ∧
      (∀ u ∈ edgeSupportUnion G x y, G.Adj f u) ∧
      G.IsClique (edgeSupportUnion G x y) := by
  obtain ⟨f,hf,hbf⟩ := D.properSupport b (edgeRight_attachment hb)
  obtain ⟨hfU,hfsee⟩ := outside_plus_support_complete hG hHole D.edge hbad hp hf hbf
  have hne : b≠f := fun h =>
    attachment_outside_residual (edgeRight_attachment hb) (h.symm ▸ hf)
  refine ⟨f,hf,hfU,hbf,hfsee,?_⟩
  intro u hu v hv huv
  exact common_neighbors_clique_of_squareFree (squareFree_of_evenHoleFree hG) hne hbf
    ⟨hp.2 u hu,hfsee u hu⟩ ⟨hp.2 v hv,hfsee v hv⟩ huv

/-- A common attachment has a clean opposite neighbour of some
component outside its support. It need not see that neighbour. -/
theorem EdgeCounterexampleData.common_misses_opposite {x y c : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hc : c ∈ edgeCommon G x y) :
    ∃ b ∈ edgeLeft G y x, ¬ G.Adj c b := by
  obtain ⟨m,hm,hcm⟩ := D.properSupport c (edgeCommon_attachment hc)
  obtain ⟨T,E,_⟩ := exists_support_component hm hcm
  obtain ⟨b,hb,hcb,_⟩ := (D.common_component_contacts hG hsmall hbad hc E).2
  exact ⟨b,hb,hcb⟩

/-- In the all-plus case, each common support is complete to U.
The clean opposite attachment misses the entire support by square
exclusion; length-two connector domination supplies completeness.

Manuscript proof: `thm:edge-induction`.
-/
theorem EdgeCounterexampleData.all_plus_common_support_complete {x y c : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hplus : ∀ b ∈ edgeLeft G y x, b ∈ edgeOppositePlus G x y)
    (hc : c ∈ edgeCommon G x y)
    {s : V} (hs : s ∈ supportIn G (edgeResidual G x y) c) :
    ∀ u ∈ edgeSupportUnion G x y, G.Adj s u := by
  obtain ⟨b,hb,hcb⟩ := D.common_misses_opposite hG hsmall hbad hc
  have hcbne : c≠b := fun he => hb.2.2 (he ▸ hc.2.1)
  have hbs : ¬ G.Adj b s := by
    intro h
    exact hcb (shared_protector_adj (squareFree_of_evenHoleFree hG) hs.2
      (Or.inr rfl : y ∈ ({x,y} : Set V)) hcbne hc.2.2 hb.2.1 hs.1 h)
  exact (outside_plus_support_complete hG hHole D.edge hbad (hplus b hb)
    hs.2 hbs).2

end EvenHoleFreeGraphs
