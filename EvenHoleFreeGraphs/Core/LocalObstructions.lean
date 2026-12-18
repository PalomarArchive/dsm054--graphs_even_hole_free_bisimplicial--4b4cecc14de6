module

public import EvenHoleFreeGraphs.Defs
public import Mathlib.Tactic

/-! Square-freeness of even-hole-free graphs, the fact that common neighbours of
nonadjacent vertices form a clique, and the claw and support predicates. Used by
the connector and attachment files. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- No induced four-cycle: there are no `a b c d` forming a cycle
`a-b-c-d-a` with the diagonals `a c` and `b d` both absent. -/
def SquareFree (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    ¬ G.Adj a c → ¬ G.Adj b d → False

omit [Fintype V] in
/-- EHF in particular excludes induced squares. The concrete four-cycle
table is checked with kernel reduction, not native evaluation. -/
theorem squareFree_of_evenHoleFree (hG : EvenHoleFree G) : SquareFree G := by
  intro a b c d hac hbd hab hbc hcd hda hnac hnbd
  let f : Fin 4 → V := fun i =>
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hab.ne, hbc.ne, hcd.ne, hda.ne]
  let e : Fin 4 ↪ V := ⟨f, hf⟩
  have htable : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by decide
  have hca : ¬ G.Adj c a := fun h => hnac h.symm
  have hdb : ¬ G.Adj d b := fun h => hnbd h.symm
  apply hG 2 (by decide) (Set.range e)
  refine ⟨by decide, e, rfl, ?_⟩
  intro i j
  rw [htable]
  fin_cases i <;> fin_cases j <;>
    simp [e, f, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm,
      hda, hda.symm, hnac, hnbd, hca, hdb]

omit [Fintype V] in
/-- In a square-free graph the shared neighbours of nonadjacent distinct
vertices form a clique.

Manuscript statement: `obs:square`.
-/
theorem common_neighbors_clique_of_squareFree
    (hG : SquareFree G) {x y : V} (hne : x ≠ y)
    (hno : ¬ G.Adj x y) :
    G.IsClique (G.neighborSet x ∩ G.neighborSet y) := by
  intro u hu v hv huv
  by_contra hno'
  exact hG x u y v hne huv
    hu.1 hu.2.symm hv.2 hv.1.symm hno hno'

/-- The neighbours of `a` inside `K`. -/
def supportIn (G : SimpleGraph V) (K : Set V) (a : V) : Set V :=
  G.neighborSet a ∩ K

/-- An induced claw with a specified centre and ordered leaves. -/
def ClawAt (G : SimpleGraph V) (a b c d : V) : Prop :=
  b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧
  ¬ G.Adj b c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d

omit [Fintype V] in
/-- A claw can be rotated cyclically without changing its centre. -/
theorem ClawAt.rotate {a b c d : V} (h : ClawAt G a b c d) :
    ClawAt G a c d b := by
  rcases h with ⟨hbc, hbd, hcd, hab, hac, had, hnbc, hnbd, hncd⟩
  exact ⟨hcd, hbc.symm, hbd.symm, hac, had, hab, hncd,
    fun h => hnbc h.symm, fun h => hnbd h.symm⟩

end EvenHoleFreeGraphs
