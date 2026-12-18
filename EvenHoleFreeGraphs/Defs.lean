module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card

/-! Statement definitions, mirrored in the independent Challenge module. -/

@[expose] public section

universe u

namespace EvenHoleFreeGraphs

variable {V : Type u} [Fintype V]

/-- A hole of length n with vertex set H: an induced copy of the cycle graph.
The explicit injection records both edges and nonedges. -/
def IsHoleOfLength (G : SimpleGraph V) (n : ℕ) (H : Set V) : Prop :=
  4 ≤ n ∧ ∃ f : Fin n ↪ V, Set.range f = H ∧
    ∀ i j : Fin n, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j

/-- A hole is an induced cycle on at least four vertices. -/
def IsHole (G : SimpleGraph V) (H : Set V) : Prop :=
  ∃ n : ℕ, IsHoleOfLength G n H

/-- No induced cycle of even length at least four. -/
def EvenHoleFree (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ H : Set V, ¬ IsHoleOfLength G (2 * k) H

/-- Vertices outside the closed neighbourhood of S. In particular, no vertex
of S itself belongs here, even when S is independent. -/
def antineighborhood (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ ∀ s ∈ S, ¬ G.Adj v s}

/-- The OPEN neighbourhood of v is a union of two cliques. The cliques may
overlap or be empty. -/
def Bisimplicial (G : SimpleGraph V) (v : V) : Prop :=
  ∃ C D : Set V, G.IsClique C ∧ G.IsClique D ∧
    G.neighborSet v = C ∪ D

/-- The first assertion of the 2008 Theorem 1.2, for a fixed graph. -/
def HoleConclusion (G : SimpleGraph V) : Prop :=
  ∀ H : Set V, IsHole G H → (antineighborhood G H).Nonempty →
    ∃ v ∈ antineighborhood G H, Bisimplicial G v

/-- The second assertion of the 2008 Theorem 1.2, for a fixed graph.
The protected clique can be empty, a singleton, or an edge. -/
def CliqueConclusion (G : SimpleGraph V) : Prop :=
  ∀ Q : Set V, G.IsClique Q → Q.ncard ≤ 2 →
    (antineighborhood G Q).Nonempty →
    ∃ v ∈ antineighborhood G Q, Bisimplicial G v

/-- The two assertions of 1.2 for all smaller EHF graphs. The quantified
vertex types are finite; Fin n representatives are included. -/
def SmallerGraphs (V : Type u) [Fintype V] : Prop :=
  ∀ (W : Type u) [Fintype W] (G' : SimpleGraph W),
    Fintype.card W < Fintype.card V → EvenHoleFree G' →
    HoleConclusion G' ∧ CliqueConclusion G'

end EvenHoleFreeGraphs
