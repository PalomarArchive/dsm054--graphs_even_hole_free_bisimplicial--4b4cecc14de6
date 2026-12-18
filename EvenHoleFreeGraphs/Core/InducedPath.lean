module

public import EvenHoleFreeGraphs.Defs

/-! Indexed induced paths. An `InducedPath G a b` of length `n` is an injective
vertex sequence `Fin (n+1) ↪ V` from `a` to `b` whose adjacencies are exactly the
consecutive pairs. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- An indexed induced path with specified ends. -/
structure InducedPath (G : SimpleGraph V) (a b : V) where
  length : ℕ
  vertices : Fin (length + 1) ↪ V
  first : vertices 0 = a
  last : vertices (Fin.last length) = b
  adj_iff : ∀ i j, G.Adj (vertices i) (vertices j) ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The vertex set of an induced path. -/
def InducedPath.support {a b : V} (p : InducedPath G a b) : Set V :=
  Set.range p.vertices

end EvenHoleFreeGraphs
