module

public import EvenHoleFreeGraphs.Core.CyclicGeometry
public import EvenHoleFreeGraphs.Core.IndexedConnector
public import EvenHoleFreeGraphs.Core.PathParity

/-! Exterior-path certificates for the graph constructions. A hole is rotated
to a changed edge or marker; its unchanged linear interval is then read as an
induced path in the original graph. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G J : SimpleGraph V}

omit [Fintype V] in
/-- Transfer a path through a graph whose incidences agree on its support,
retaining its indexed vertices. -/
theorem InducedPath.transfer_same_support {x y : V} (P : InducedPath J x y)
    (hagree : ∀ u ∈ P.support, ∀ v ∈ P.support, G.Adj u v ↔ J.Adj u v) :
    ∃ Q : InducedPath G x y, Q.length=P.length ∧
      Q.support=P.support ∧ Q.interior=P.interior := by
  let Q : InducedPath G x y := {
    length := P.length
    vertices := P.vertices
    first := P.first
    last := P.last
    adj_iff := fun i j =>
      (hagree _ ⟨i,rfl⟩ _ ⟨j,rfl⟩).trans (P.adj_iff i j)
  }
  exact ⟨Q,rfl,rfl,rfl⟩

omit [Fintype V] in
/-- A two-edge closure through a common neighbour `c` of the path ends forces
odd path length, provided `c` misses the interior of the path.

Manuscript statement: `obs:shared-parity`.
Manuscript statement: `cor:shortening`.
-/
theorem exterior_odd_of_common_neighbor (hG : EvenHoleFree G)
    {a b c : V} (P : InducedPath G a b)
    (hne : a≠b) (hno : ¬ G.Adj a b)
    (hac : G.Adj a c) (hcb : G.Adj c b)
    (hc : c ∉ P.interior) (hmiss : ∀ v ∈ P.interior, ¬ G.Adj c v) :
    P.length%2=1 := by
  exact inducedPath_sector_odd hG P (by have := P.two_le_length hne hno; omega)
    hac hcb hc hmiss

/-- An odd bypass `Q` between the ends of `P`, with disjoint anticomplete
interiors, forces `P` to have even length. In particular a replacement edge is safe.

Manuscript statement: `cor:shortening`.
-/
theorem exterior_even_of_odd_bypass (hG : EvenHoleFree G)
    {a b : V} (P Q : InducedPath G a b)
    (hP : 2 ≤ P.length) (hQ : 2 ≤ Q.length)
    (hd : Disjoint P.interior Q.interior)
    (ha : Anticomplete G P.interior Q.interior)
    (hodd : Q.length%2=1) : P.length%2=0 := by
  have hp := two_paths_opposite_parity hG P Q hP hQ hd ha
  omega

end EvenHoleFreeGraphs
