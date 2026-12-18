module

public import EvenHoleFreeGraphs.Edge.DirectGate
public import EvenHoleFreeGraphs.Core.FirstTargetPath
public import EvenHoleFreeGraphs.Core.ResidualComponents

/-! Residual gate set. The gate set consists of the residual vertices outside
the support union that are complete to that union. The minus component is taken
in the residual with the gate set removed (see `Edge/BoundaryData.lean`), so this
set isolates the complete boundary used in edge protection. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The gate set: residual vertices outside the support union that are adjacent to every vertex of the union. -/
def edgeGateSet (G : SimpleGraph V) (x y : V) : Set V :=
  {t | t∈edgeResidual G x y \ edgeSupportUnion G x y ∧
    ∀ u∈edgeSupportUnion G x y, G.Adj t u}

end EvenHoleFreeGraphs
