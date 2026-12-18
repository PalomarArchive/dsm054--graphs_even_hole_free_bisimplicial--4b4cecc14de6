module

public import EvenHoleFreeGraphs.Edge.ProtectorReplacement
public import EvenHoleFreeGraphs.Construction.AnchoredRestoration
public import EvenHoleFreeGraphs.Induction.LocalProtection
public import EvenHoleFreeGraphs.Edge.AllPlusCompression

/-! Exhaust the nonclique-side branch by local protection in the all-plus case or
local gate separation and protector replacement. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Every exclusive side is a clique in a protected-edge
counterexample. Use an original protecting edge in the all-plus
case; otherwise separate at the local gate boundary and replace
the omitted region. -/
theorem EdgeCounterexampleData.left_clique {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    G.IsClique (edgeLeft G x y) := by
  classical
  by_contra hA
  by_cases hminus : ∃ b, b ∈ edgeOppositeMinus G x y
  · obtain ⟨b,hb⟩ := hminus
    obtain ⟨T,B⟩ := D.exists_full_gate_boundary_data hG hHole hbad hA hb
    exact B.replacement_impossible D hG hsmall hHole hbad hA
  · apply D.all_plus_impossible hG hsmall hHole hbad hA
    intro b hb
    exact (D.opposite_cases hG hHole hbad hb).resolve_right (fun h => hminus ⟨b,h⟩)

/-- Under the counterexample hypotheses, both exclusive families are cliques. -/
theorem EdgeCounterexampleData.exclusive_cliques {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    G.IsClique (edgeLeft G x y) ∧ G.IsClique (edgeLeft G y x) := by
  have he := edgeResidual_symm (G:=G) x y
  have hbad' : ∀ m ∈ edgeResidual G y x, ¬ Bisimplicial G m :=
    fun m hm => hbad m (he.symm ▸ hm)
  exact ⟨D.left_clique hG hsmall hHole hbad,D.symm_data.left_clique hG hsmall hHole hbad'⟩

end EvenHoleFreeGraphs
