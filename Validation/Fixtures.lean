module

public import Challenge
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation

/-! Concrete labelled graphs defined by independent edge lists, not by
the predicates being validated. Only Challenge and Mathlib are imported. -/

@[expose] public section

namespace EvenHoleFreeGraphs.Validation

/-- The simple graph on `Fin n` whose edges are the listed pairs, symmetrised. -/
def edgeGraph {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => (a,b) ∈ edges)

/-- Decidability of adjacency in `edgeGraph`, read directly from the list. -/
instance {n : ℕ} (edges : List (Fin n × Fin n)) :
    DecidableRel (edgeGraph edges).Adj :=
  fun a b => inferInstanceAs
    (Decidable (a ≠ b ∧ ((a,b) ∈ edges ∨ (b,a) ∈ edges)))

/-- The graph on no vertices. -/
abbrev emptyGraph : SimpleGraph (Fin 0) := edgeGraph []
/-- A single isolated vertex. -/
abbrev isolated : SimpleGraph (Fin 1) := edgeGraph []
/-- Four isolated vertices. -/
abbrev edgeless4 : SimpleGraph (Fin 4) := edgeGraph []
/-- The path on five vertices. -/
abbrev path5 : SimpleGraph (Fin 5) := edgeGraph [(0,1),(1,2),(2,3),(3,4)]
/-- The claw: a centre `0` with three leaves. -/
abbrev claw : SimpleGraph (Fin 4) := edgeGraph [(0,1),(0,2),(0,3)]
/-- The triangle `K₃`. -/
abbrev triangle : SimpleGraph (Fin 3) := edgeGraph [(0,1),(1,2),(2,0)]
/-- The four-cycle `C₄`, an even hole. -/
abbrev square : SimpleGraph (Fin 4) := edgeGraph [(0,1),(1,2),(2,3),(3,0)]
/-- The five-cycle `C₅`. -/
abbrev pentagon : SimpleGraph (Fin 5) := edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,0)]
/-- The six-cycle `C₆`. -/
abbrev hexagon : SimpleGraph (Fin 6) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]
/-- The seven-cycle `C₇`. -/
abbrev heptagon : SimpleGraph (Fin 7) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)]
/-- The diamond: `K₄` minus one edge. -/
abbrev diamond : SimpleGraph (Fin 4) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,0),(0,2)]
/-- The complete graph `K₄`. -/
abbrev complete4 : SimpleGraph (Fin 4) :=
  edgeGraph [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

-- Vertex 5 is the centre; its neighbourhood is a C5, not a claw.
/-- The wheel on a five-rim with centre `5`. -/
abbrev fiveWheel : SimpleGraph (Fin 6) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,0),
    (5,0),(5,1),(5,2),(5,3),(5,4)]

-- Vertex 5 is attached to the rim; vertex 6 is isolated.
/-- A five-cycle with one pendant vertex `5` attached to `0`. -/
abbrev pentagonTail : SimpleGraph (Fin 7) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5)]

/-- The five-wheel of `fiveWheel` with an extra isolated vertex `6`. -/
abbrev wheelWithIsolate : SimpleGraph (Fin 7) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,0),
    (5,0),(5,1),(5,2),(5,3),(5,4)]

/-- The Petersen graph. -/
abbrev petersen : SimpleGraph (Fin 10) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,0),
    (0,5),(1,6),(2,7),(3,8),(4,9),
    (5,7),(7,9),(9,6),(6,8),(8,5)]

/-- The complete bipartite graph `K₃,₃`. -/
abbrev k33 : SimpleGraph (Fin 6) :=
  edgeGraph [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]

-- A square and a disjoint K3,3. Protection is false on the square:
-- its entire antineighbourhood consists of non-bisimplicial vertices.
/-- A disjoint union of a four-cycle and `K₃,₃`. -/
abbrev squareAndK33 : SimpleGraph (Fin 10) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,0),
    (4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9)]

end EvenHoleFreeGraphs.Validation
