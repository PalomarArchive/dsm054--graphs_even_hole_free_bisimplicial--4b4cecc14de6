module

public import Validation.Fixtures

/-! The finite bisimpliciality test searches for a partition of the open
neighbourhood into two cliques. `bisimpTest_iff` shows this is equivalent to
the Challenge's `Bisimplicial`, which allows overlapping covers. -/

@[expose] public section

namespace EvenHoleFreeGraphs.Validation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The open neighbourhood of `v` as a finset. -/
def neighbours (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (G.Adj v)

/-- The antineighbourhood of `S` as a finset: vertices outside `S` with no neighbour in `S`. -/
def anti (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v s)

/-- The finset `anti` agrees with the `antineighborhood` of the Challenge. -/
theorem anti_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (anti G S : Set V) = antineighborhood G (S : Set V) := by
  ext v
  change v ∈ anti G S ↔ v ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v s
  simp [anti]

/-- If `anti G S` equals `T`, then the antineighbourhood of `S` equals `T`. -/
theorem anti_exact (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (h : anti G S = T) : antineighborhood G (S : Set V) = (T : Set V) := by
  rw [← anti_eq,h]

/-- A finset is a clique when any two distinct members are adjacent. -/
def CliqueTest (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ a b : V, a ∈ C → b ∈ C → a ≠ b → G.Adj a b

/-- Decidability of `CliqueTest`, by unfolding the definition. -/
instance (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Decidable (CliqueTest G C) := by
  unfold CliqueTest
  infer_instance

omit [Fintype V] [DecidableEq V] in
/-- `CliqueTest` is equivalent to `IsClique` on the underlying set. -/
theorem cliqueTest_iff (G : SimpleGraph V) (C : Finset V) :
    CliqueTest G C ↔ G.IsClique (C : Set V) := by
  constructor
  · intro h a ha b hb hab
    exact h a b ha hb hab
  · intro h a b ha hb hab
    exact h ha hb hab

/-- Finite bisimpliciality test: the open neighbourhood of `v` splits into two cliques `C` and its complement in the neighbourhood. -/
def BisimpTest (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  ∃ C : Finset V, C ⊆ neighbours G v ∧ CliqueTest G C ∧
    CliqueTest G (neighbours G v \ C)

/-- Decidability of `BisimpTest`, by unfolding the definition. -/
instance (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Decidable (BisimpTest G v) := by
  unfold BisimpTest
  infer_instance

/-- The partition test `BisimpTest` is equivalent to `Bisimplicial`, which allows overlapping covers. -/
theorem bisimpTest_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    BisimpTest G v ↔ Bisimplicial G v := by
  constructor
  · rintro ⟨C,hsub,hC,hD⟩
    refine ⟨(C : Set V), (↑(neighbours G v \ C) : Set V),
      (cliqueTest_iff G C).mp hC, (cliqueTest_iff G _).mp hD, ?_⟩
    ext w
    change G.Adj v w ↔ w ∈ C ∨ w ∈ neighbours G v \ C
    constructor
    · intro hw
      by_cases hc : w ∈ C
      · exact Or.inl hc
      · exact Or.inr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,hc⟩)
    · rintro (hw|hw)
      · exact (Finset.mem_filter.mp (hsub hw)).2
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  · classical
    rintro ⟨C,D,hC,hD,hcover⟩
    have hmem (w : V) : G.Adj v w ↔ w ∈ C ∨ w ∈ D := by
      change w ∈ G.neighborSet v ↔ _
      rw [hcover]
      rfl
    refine ⟨C.toFinset,?_,?_,?_⟩
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmem w).mpr (Or.inl (Set.mem_toFinset.mp hw))⟩
    · intro a b ha hb hab
      exact hC (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb) hab
    · have inD (w : V) (hw : w ∈ neighbours G v \ C.toFinset) : w ∈ D := by
        obtain ⟨hwN,hwC⟩ := Finset.mem_sdiff.mp hw
        exact ((hmem w).mp (Finset.mem_filter.mp hwN).2).resolve_left
          (fun hc => hwC (Set.mem_toFinset.mpr hc))
      intro a b ha hb hab
      exact hD (inD a ha) (inD b hb) hab

omit [Fintype V] [DecidableEq V] in
/-- Three independent neighbours refute the actual two-clique-cover
predicate directly. This is sufficient, not necessary, for failure. -/
theorem not_bisimp_of_three (G : SimpleGraph V) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) :
    ¬ Bisimplicial G v := by
  rintro ⟨C,D,hC,hD,hcover⟩
  have cover (w : V) (hw : G.Adj v w) : w ∈ C ∨ w ∈ D := by
    have hw' : w ∈ G.neighborSet v := hw
    rw [hcover] at hw'
    exact hw'
  rcases cover a ha with ha'|ha' <;>
    rcases cover b hb with hb'|hb' <;>
    rcases cover c hc with hc'|hc' <;>
    first
    | exact hnab (hC ha' hb' hab)
    | exact hnac (hC ha' hc' hac)
    | exact hnbc (hC hb' hc' hbc)
    | exact hnab (hD ha' hb' hab)
    | exact hnac (hD ha' hc' hac)
    | exact hnbc (hD hb' hc' hbc)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Every vertex of `emptyGraph` is bisimplicial (vacuously). -/
theorem emptyGraph_all_bisimplicial (v : Fin 0) : Bisimplicial emptyGraph v :=
  (bisimpTest_iff emptyGraph v).mp ((by decide : ∀ w : Fin 0, BisimpTest emptyGraph w) v)

/-- Every vertex of `isolated` is bisimplicial. -/
theorem isolated_all_bisimplicial (v : Fin 1) : Bisimplicial isolated v :=
  (bisimpTest_iff isolated v).mp ((by decide : ∀ w : Fin 1, BisimpTest isolated w) v)

/-- Every vertex of `edgeless4` is bisimplicial. -/
theorem edgeless4_all_bisimplicial (v : Fin 4) : Bisimplicial edgeless4 v :=
  (bisimpTest_iff edgeless4 v).mp ((by decide : ∀ w : Fin 4, BisimpTest edgeless4 w) v)

/-- Every vertex of `path5` is bisimplicial. -/
theorem path5_all_bisimplicial (v : Fin 5) : Bisimplicial path5 v :=
  (bisimpTest_iff path5 v).mp ((by decide : ∀ w : Fin 5, BisimpTest path5 w) v)

/-- Every vertex of `triangle` is bisimplicial. -/
theorem triangle_all_bisimplicial (v : Fin 3) : Bisimplicial triangle v :=
  (bisimpTest_iff triangle v).mp ((by decide : ∀ w : Fin 3, BisimpTest triangle w) v)

/-- Every vertex of `square` is bisimplicial. -/
theorem square_all_bisimplicial (v : Fin 4) : Bisimplicial square v :=
  (bisimpTest_iff square v).mp ((by decide : ∀ w : Fin 4, BisimpTest square w) v)

/-- Every vertex of `pentagon` is bisimplicial. -/
theorem pentagon_all_bisimplicial (v : Fin 5) : Bisimplicial pentagon v :=
  (bisimpTest_iff pentagon v).mp ((by decide : ∀ w : Fin 5, BisimpTest pentagon w) v)

/-- Every vertex of `hexagon` is bisimplicial. -/
theorem hexagon_all_bisimplicial (v : Fin 6) : Bisimplicial hexagon v :=
  (bisimpTest_iff hexagon v).mp ((by decide : ∀ w : Fin 6, BisimpTest hexagon w) v)

/-- Every vertex of `heptagon` is bisimplicial. -/
theorem heptagon_all_bisimplicial (v : Fin 7) : Bisimplicial heptagon v :=
  (bisimpTest_iff heptagon v).mp ((by decide : ∀ w : Fin 7, BisimpTest heptagon w) v)

/-- Every vertex of `diamond` is bisimplicial. -/
theorem diamond_all_bisimplicial (v : Fin 4) : Bisimplicial diamond v :=
  (bisimpTest_iff diamond v).mp ((by decide : ∀ w : Fin 4, BisimpTest diamond w) v)

/-- Every vertex of `complete4` is bisimplicial. -/
theorem complete4_all_bisimplicial (v : Fin 4) : Bisimplicial complete4 v :=
  (bisimpTest_iff complete4 v).mp ((by decide : ∀ w : Fin 4, BisimpTest complete4 w) v)

/-- The centre of `claw` is not bisimplicial. -/
theorem claw_centre_not_bisimplicial : ¬ Bisimplicial claw 0 :=
  fun h => (by decide : ¬ BisimpTest claw 0) ((bisimpTest_iff claw 0).mpr h)

/-- Every leaf of `claw` is bisimplicial. -/
theorem claw_leaves_bisimplicial (v : Fin 4) (hv : v ≠ 0) : Bisimplicial claw v :=
  (bisimpTest_iff claw v).mp
    ((by decide : ∀ w : Fin 4, w ≠ 0 → BisimpTest claw w) v hv)

-- The wheel centre is not bisimplicial despite having no independent
-- triple in its neighbourhood. Testing claw-freeness alone would fail.
/-- The centre of `fiveWheel` is not bisimplicial. -/
theorem wheel_centre_not_bisimplicial : ¬ Bisimplicial fiveWheel 5 :=
  fun h => (by decide : ¬ BisimpTest fiveWheel 5) ((bisimpTest_iff fiveWheel 5).mpr h)

/-- Every rim vertex of `fiveWheel` is bisimplicial. -/
theorem wheel_rim_bisimplicial (v : Fin 6) (hv : v ≠ 5) :
    Bisimplicial fiveWheel v :=
  (bisimpTest_iff fiveWheel v).mp
    ((by decide : ∀ w : Fin 6, w ≠ 5 → BisimpTest fiveWheel w) v hv)

/-- The neighbourhood of the wheel centre has no independent triple. -/
theorem wheel_centre_no_independent_triple :
    ∀ a b c : Fin 6, fiveWheel.Adj 5 a → fiveWheel.Adj 5 b →
      fiveWheel.Adj 5 c → a ≠ b → a ≠ c → b ≠ c →
      fiveWheel.Adj a b ∨ fiveWheel.Adj a c ∨ fiveWheel.Adj b c := by decide

/-- No vertex of `k33` is bisimplicial. -/
theorem k33_none_bisimplicial (v : Fin 6) : ¬ Bisimplicial k33 v :=
  fun h => (by decide : ∀ w : Fin 6, ¬ BisimpTest k33 w) v
    ((bisimpTest_iff k33 v).mpr h)

-- The protector itself must be excluded even if it has no neighbours.
/-- Antineighbourhood of a singleton in `edgeless4`. -/
theorem edgeless_anti_singleton :
    antineighborhood edgeless4 (↑({0} : Finset (Fin 4)) : Set (Fin 4)) =
      ↑({1,2,3} : Finset (Fin 4)) :=
  anti_exact edgeless4 {0} {1,2,3} (by decide)

/-- Antineighbourhood of an independent pair in `edgeless4`. -/
theorem edgeless_anti_independent_pair :
    antineighborhood edgeless4 (↑({0,2} : Finset (Fin 4)) : Set (Fin 4)) =
      ↑({1,3} : Finset (Fin 4)) :=
  anti_exact edgeless4 {0,2} {1,3} (by decide)

/-- Antineighbourhood of the empty set in `path5` is all of `path5`. -/
theorem path_anti_empty :
    antineighborhood path5 (↑(∅ : Finset (Fin 5)) : Set (Fin 5)) =
      ↑(Finset.univ : Finset (Fin 5)) :=
  anti_exact path5 ∅ Finset.univ (by decide)

/-- Antineighbourhood of an edge in `path5`. -/
theorem path_anti_edge :
    antineighborhood path5 (↑({0,1} : Finset (Fin 5)) : Set (Fin 5)) =
      ↑({3,4} : Finset (Fin 5)) :=
  anti_exact path5 {0,1} {3,4} (by decide)

/-- Antineighbourhood of the centre of `claw` is empty. -/
theorem claw_anti_centre :
    antineighborhood claw (↑({0} : Finset (Fin 4)) : Set (Fin 4)) =
      ↑(∅ : Finset (Fin 4)) :=
  anti_exact claw {0} ∅ (by decide)

/-- Antineighbourhood of the five-cycle in `pentagonTail` is its pendant vertex. -/
theorem tail_anti_hole :
    antineighborhood pentagonTail (↑({0,1,2,3,4} : Finset (Fin 7)) : Set (Fin 7)) =
      ↑({6} : Finset (Fin 7)) :=
  anti_exact pentagonTail {0,1,2,3,4} {6} (by decide)

/-- Antineighbourhood of the rim of `fiveWheel` is empty. -/
theorem wheel_anti_rim :
    antineighborhood fiveWheel (↑({0,1,2,3,4} : Finset (Fin 6)) : Set (Fin 6)) =
      ↑(∅ : Finset (Fin 6)) :=
  anti_exact fiveWheel {0,1,2,3,4} ∅ (by decide)

end EvenHoleFreeGraphs.Validation
