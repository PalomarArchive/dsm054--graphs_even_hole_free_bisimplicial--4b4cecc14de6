module

public import EvenHoleFreeGraphs.Core.Holes

/-! Explicit certificate that a six-vertex configuration is an induced six-hole,
with no assumption on other cycle lengths. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Two nonadjacent representatives with opposite private contacts
on each of two anticomplete cliques form an induced six-hole.
Only exclusion of six-holes is required. -/
theorem two_coordinate_six_hole_impossible
    (h6 : ∀ H : Set V, ¬ IsHoleOfLength G 6 H) {m n i i' j j' : V}
    (hmn : m ≠ n) (hii : i ≠ i') (hjj : j ≠ j')
    (hmi : G.Adj m i) (hni' : G.Adj n i')
    (hmj : G.Adj m j) (hnj' : G.Adj n j')
    (hii' : G.Adj i i') (hjj' : G.Adj j j')
    (hmn' : ¬ G.Adj m n)
    (hmi' : ¬ G.Adj m i') (hni : ¬ G.Adj n i)
    (hmj' : ¬ G.Adj m j') (hnj : ¬ G.Adj n j)
    (hij : ¬ G.Adj i j) (hij' : ¬ G.Adj i j')
    (hi'j : ¬ G.Adj i' j) (hi'j' : ¬ G.Adj i' j')
    (hdis : m ≠ i ∧ m ≠ i' ∧ m ≠ j ∧ m ≠ j' ∧
      n ≠ i ∧ n ≠ i' ∧ n ≠ j ∧ n ≠ j' ∧
      i ≠ j ∧ i ≠ j' ∧ i' ≠ j ∧ i' ≠ j') : False := by
  classical
  obtain ⟨hmiN,hmi'N,hmjN,hmj'N,hniN,hni'N,hnjN,hnj'N,
    hijN,hij'N,hi'jN,hi'j'N⟩ := hdis
  let f : Fin 6 → V := fun k =>
    if k.val = 0 then m else if k.val = 1 then i else
    if k.val = 2 then i' else if k.val = 3 then n else
    if k.val = 4 then j' else j
  have hf : Function.Injective f := by
    intro a b he
    fin_cases a <;> fin_cases b <;>
      simp_all [f,ne_comm]
  have hs {u v : V} (h : ¬ G.Adj u v) : ¬ G.Adj v u :=
    fun he => h he.symm
  let e : Fin 6 ↪ V := ⟨f,hf⟩
  apply h6 (Set.range e)
  refine ⟨by decide,e,rfl,?_⟩
  intro a b
  rw [cycle_adj_indices (by decide : 4 ≤ 6)]
  fin_cases a <;> fin_cases b <;>
    simp [e,f,hmi,hmi.symm,hni',hni'.symm,hmj,hmj.symm,
      hnj',hnj'.symm,hii',hii'.symm,hjj',hjj'.symm,
      hmn',hs hmn',hmi',hs hmi',hni,hs hni,
      hmj',hs hmj',hnj,hs hnj,hij,hs hij,
      hij',hs hij',hi'j,hs hi'j,hi'j',hs hi'j']

end EvenHoleFreeGraphs
