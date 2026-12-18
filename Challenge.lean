module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card

/-!
# Even-hole-free graphs: Comparator challenge

The targets are the exact inductive Theorem 3.1 of the 2008 paper,
both unconditional assertions of Theorem 1.2 (individually and jointly),
and the ordinary bisimplicial-vertex corollary. This independent
statement-only challenge imports only Mathlib.
-/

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
overlap or be empty, as in the original paper. -/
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

namespace EvenHoleFreeGraphs

/-- Addario-Berry–Chudnovsky–Havet–Reed–Seymour (2008), Theorem 3.1.
The hypothesis is the full original Theorem 1.2 on strictly smaller graphs,
not the desired conclusion for the present graph. -/
theorem hole_protection_induction {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (H : Set V) (hH : IsHole G H)
    (hnd : (antineighborhood G H).Nonempty) :
    ∃ v ∈ antineighborhood G H, Bisimplicial G v := by
  sorry

/-- The protected-hole assertion of the 2008 Theorem 1.2,
without a smaller-order hypothesis. -/
theorem hole_protection {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : EvenHoleFree G) (H : Set V) (hH : IsHole G H)
    (hnd : (antineighborhood G H).Nonempty) :
    ∃ v ∈ antineighborhood G H, Bisimplicial G v := by
  sorry

/-- The protected-clique assertion of the 2008 Theorem 1.2,
without a smaller-order hypothesis. The clique may have size 0, 1 or 2. -/
theorem clique_protection {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : EvenHoleFree G) (Q : Set V) (hQ : G.IsClique Q)
    (hcard : Q.ncard ≤ 2) (hnd : (antineighborhood G Q).Nonempty) :
    ∃ v ∈ antineighborhood G Q, Bisimplicial G v := by
  sorry

/-- Both assertions of the 2008 Theorem 1.2, unconditionally. -/
theorem simultaneous_protection {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : EvenHoleFree G) :
    HoleConclusion G ∧ CliqueConclusion G := by
  sorry

/-- Every nonempty finite even-hole-free graph has a bisimplicial vertex. -/
theorem exists_bisimplicial {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : EvenHoleFree G) (hV : Nonempty V) :
    ∃ v, Bisimplicial G v := by
  sorry

end EvenHoleFreeGraphs
