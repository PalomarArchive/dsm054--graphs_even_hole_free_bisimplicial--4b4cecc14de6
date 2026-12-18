module

public import EvenHoleFreeGraphs.Core.IndexedConnector
public import EvenHoleFreeGraphs.Core.Theta

/-! The two-sided boundary argument. The parity assumptions are separated from
the geometric certificate of concatenation. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The neighbours of m meeting both separated connected regions
form a clique, by using the singleton m as the third theta region.

Manuscript statement: `lem:two-sided`.
-/
theorem two_sided_boundary_clique (hG : EvenHoleFree G)
    {D E : Set V} {m : V}
    (hD : CutConnected G D) (hE : CutConnected G E)
    (hDE : BranchSeparated G D E)
    (hmD : m ∉ D) (hmE : m ∉ E)
    (hmD' : ∀ u ∈ D, ¬ G.Adj m u)
    (hmE' : ∀ u ∈ E, ¬ G.Adj m u) :
    G.IsClique {x | G.Adj m x ∧ HasContact G x D ∧ HasContact G x E} := by
  intro x hx y hy hxy
  by_contra hn
  have hd : Disjoint D ({m} : Set V) := Set.disjoint_left.mpr
    (fun u hu he => hmD (he ▸ hu))
  have he : Disjoint E ({m} : Set V) := Set.disjoint_left.mpr
    (fun u hu he => hmE (he ▸ hu))
  have haD : Anticomplete G D ({m} : Set V) := by
    intro u hu v hv hadj
    have hv' : v=m := hv
    exact hmD' u hu (hv' ▸ hadj.symm)
  have haE : Anticomplete G E ({m} : Set V) := by
    intro u hu v hv hadj
    have hv' : v=m := hv
    exact hmE' u hu (hv' ▸ hadj.symm)
  exact three_connected_sets_impossible hG hxy hn hD hE
    (cutConnected_singleton m) hDE.1 hd he hDE.2 haD haE
    hx.2.1 hy.2.1 hx.2.2 hy.2.2 ⟨m,rfl,hx.1.symm⟩ ⟨m,rfl,hy.1.symm⟩

end EvenHoleFreeGraphs
