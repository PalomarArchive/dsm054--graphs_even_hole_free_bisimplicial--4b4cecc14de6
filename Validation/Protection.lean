module

public import Validation.Holes
public import Validation.Neighbourhoods

/-! Fixed-graph protection conclusions, including instances outside the
theorem's hypotheses. Nothing here uses the Challenge theorems, which contain
placeholders. -/

@[expose] public section

namespace EvenHoleFreeGraphs.Validation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set `S` passes the witness test if a nonempty antineighbourhood yields a bisimplicial vertex in it. -/
def WitnessTest (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  (anti G S).Nonempty → ∃ v : V, v ∈ anti G S ∧ BisimpTest G v

/-- Decidability of `WitnessTest`, by unfolding the definition. -/
instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (WitnessTest G S) := by
  unfold WitnessTest
  infer_instance

/-- A passing witness test gives a bisimplicial vertex in the antineighbourhood of `S`. -/
theorem witness_of_test (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (h : WitnessTest G S) (hn : (antineighborhood G (S : Set V)).Nonempty) :
    ∃ v ∈ antineighborhood G (S : Set V), Bisimplicial G v := by
  rw [← anti_eq G S] at hn ⊢
  obtain ⟨v,hv⟩ := hn
  obtain ⟨w,hw,hb⟩ := h ⟨v,hv⟩
  exact ⟨w,hw,(bisimpTest_iff G w).mp hb⟩

/-- The hole conclusion follows from a witness test on every two-regular set of size at least four. -/
theorem holeConclusion_of_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ S : Finset V, 4 ≤ S.card → TwoRegular G S → WitnessTest G S) :
    HoleConclusion G := by
  intro H hH hn
  obtain ⟨n,hh⟩ := hH
  obtain ⟨S,hS,hcard,hr⟩ := hole_finset_certificate G hh
  rw [← hS] at hn ⊢
  exact witness_of_test G S (h S (by rw [hcard]; exact hh.1) hr) hn

/-- The clique conclusion follows from a witness test on every clique of size at most two. -/
theorem cliqueConclusion_of_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ S : Finset V, CliqueTest G S → S.card ≤ 2 → WitnessTest G S) :
    CliqueConclusion G := by
  classical
  intro Q hQ hcard hn
  let S := Q.toFinset
  have hS : (S : Set V) = Q := by simp [S]
  have hcard' : S.card ≤ 2 := by
    rw [← Set.ncard_coe_finset,hS]
    exact hcard
  rw [← hS] at hQ hn ⊢
  exact witness_of_test G S (h S ((cliqueTest_iff G S).mpr hQ) hcard') hn

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- `emptyGraph` satisfies the hole conclusion. -/
theorem empty_holeConclusion : HoleConclusion emptyGraph :=
  holeConclusion_of_certificate emptyGraph (by decide)

/-- `emptyGraph` satisfies the clique conclusion. -/
theorem empty_cliqueConclusion : CliqueConclusion emptyGraph :=
  cliqueConclusion_of_certificate emptyGraph (by decide)

/-- `isolated` satisfies the clique conclusion. -/
theorem isolated_cliqueConclusion : CliqueConclusion isolated :=
  cliqueConclusion_of_certificate isolated (by decide)

/-- `claw` satisfies the clique conclusion. -/
theorem claw_cliqueConclusion : CliqueConclusion claw :=
  cliqueConclusion_of_certificate claw (by decide)

/-- `pentagonTail` satisfies the hole conclusion. -/
theorem tail_holeConclusion : HoleConclusion pentagonTail :=
  holeConclusion_of_certificate pentagonTail (by decide)

/-- `fiveWheel` satisfies the hole conclusion. -/
theorem wheel_holeConclusion : HoleConclusion fiveWheel :=
  holeConclusion_of_certificate fiveWheel (by decide)

/-- `wheelWithIsolate` satisfies the hole conclusion. -/
theorem wheelWithIsolate_holeConclusion : HoleConclusion wheelWithIsolate :=
  holeConclusion_of_certificate wheelWithIsolate (by decide)

/-- `wheelWithIsolate` satisfies the clique conclusion. -/
theorem wheelWithIsolate_cliqueConclusion : CliqueConclusion wheelWithIsolate :=
  cliqueConclusion_of_certificate wheelWithIsolate (by decide)

-- Protection conclusions are not definitions of even-hole-freeness:
-- a square violates EHF but both protection conclusions hold.
/-- `square` satisfies the hole conclusion, although it is not even-hole-free. -/
theorem square_holeConclusion : HoleConclusion square :=
  holeConclusion_of_certificate square (by decide)

/-- `square` satisfies the clique conclusion. -/
theorem square_cliqueConclusion : CliqueConclusion square :=
  cliqueConclusion_of_certificate square (by decide)

/-- `k33` violates the clique conclusion. -/
theorem k33_not_cliqueConclusion : ¬ CliqueConclusion k33 := by
  intro h
  have hn : (antineighborhood k33 (∅ : Set (Fin 6))).Nonempty := by
    refine ⟨0,?_⟩
    simp [antineighborhood]
  obtain ⟨v,_,hv⟩ := h ∅ SimpleGraph.isClique_empty (by simp) hn
  exact k33_none_bisimplicial v hv

/-- Every vertex of `squareAndK33` with index at least four is not bisimplicial. -/
theorem squareAndK33_bad_residual (v : Fin 10) (hv : 4 ≤ v.val) :
    ¬ Bisimplicial squareAndK33 v := by
  by_cases hl : v.val < 7
  · have ha : ∀ w : Fin 10, 4 ≤ w.val → w.val < 7 →
        squareAndK33.Adj w 7 ∧ squareAndK33.Adj w 8 ∧ squareAndK33.Adj w 9 := by decide
    obtain ⟨h7,h8,h9⟩ := ha v hv hl
    exact not_bisimp_of_three squareAndK33 h7 h8 h9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have ha : ∀ w : Fin 10, 7 ≤ w.val →
        squareAndK33.Adj w 4 ∧ squareAndK33.Adj w 5 ∧ squareAndK33.Adj w 6 := by decide
    obtain ⟨h4,h5,h6⟩ := ha v (by omega)
    exact not_bisimp_of_three squareAndK33 h4 h5 h6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `squareAndK33` violates the hole conclusion. -/
theorem squareAndK33_not_holeConclusion : ¬ HoleConclusion squareAndK33 := by
  intro h
  let S : Finset (Fin 10) := {0,1,2,3}
  have ha : antineighborhood squareAndK33 (S : Set (Fin 10)) =
      ↑({4,5,6,7,8,9} : Finset (Fin 10)) :=
    anti_exact squareAndK33 S {4,5,6,7,8,9} (by
      change anti squareAndK33 {0,1,2,3} = {4,5,6,7,8,9}
      decide)
  have hn : (antineighborhood squareAndK33 (S : Set (Fin 10))).Nonempty := by
    rw [ha]
    refine ⟨4,?_⟩
    change (4 : Fin 10) ∈ ({4,5,6,7,8,9} : Finset (Fin 10))
    decide
  obtain ⟨v,hv,hb⟩ := h (S : Set (Fin 10)) ⟨4,squareAndK33_hole⟩ hn
  rw [ha] at hv
  have hge : ∀ w : Fin 10, w ∈ ({4,5,6,7,8,9} : Finset (Fin 10)) →
      4 ≤ w.val := by decide
  exact squareAndK33_bad_residual v (hge v hv) hb

/-- The induction premise at order zero has no smaller types. -/
theorem smallerGraphs_zero : SmallerGraphs (Fin 0) := by
  intro W _ G hcard hG
  simp at hcard

/-- The induction premise at order one ranges only over empty types;
the nonempty-antineighbourhood hypotheses cannot be satisfied. -/
theorem smallerGraphs_one : SmallerGraphs (Fin 1) := by
  intro W _ G hcard hG
  have hz : Fintype.card W = 0 := by
    have h1 : Fintype.card (Fin 1) = 1 := by simp
    omega
  let : IsEmpty W := Fintype.card_eq_zero_iff.mp hz
  constructor
  · rintro H hH ⟨v,hv⟩
    exact isEmptyElim v
  · rintro Q hQ hcard ⟨v,hv⟩
    exact isEmptyElim v

end EvenHoleFreeGraphs.Validation
