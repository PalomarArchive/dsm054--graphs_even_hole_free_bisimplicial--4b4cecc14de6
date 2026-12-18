module

public import EvenHoleFreeGraphs.Boundary.Finite

/-! Sharpness of the headline graph-theoretic assertions. The examples
preserve the other essential hypotheses wherever possible. They are
not intended as an exhaustive sharpness audit of subsidiary lemmas. -/

@[expose] public section

namespace EvenHoleFreeGraphs.Boundary

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

/-- Extension of the seven-vertex counterexample in Addario-Berry,
Chudnovsky, Havet, Reed and Seymour (2008), Section 1, following
Theorem 1.2 (DOI: 10.1016/j.jctb.2007.12.006).
Vertices 0–6 induce their subdivided K4: subdivide the three edges
incident with vertex 6. Vertex 7 extends the opposite triangle to
a K4, allowing the same example to test non-induced cycle protection. -/
def triangleProtector : SimpleGraph (Fin 8) :=
  edgeGraph [(0,1),(1,2),(0,2),(0,7),(1,7),(2,7),
    (0,3),(1,4),(2,5),(3,6),(4,6),(5,6)]

instance : DecidableRel triangleProtector.Adj := by
  unfold triangleProtector
  infer_instance

/-- `triangleProtector` has no even hole. -/
theorem triangleProtector_evenHoleFree : EvenHoleFree triangleProtector :=
  evenHoleFree_of_certificate triangleProtector (by decide)

/-- Vertex `6` centres a claw with leaves `3, 4, 5`, and is not
bisimplicial in `triangleProtector`. -/
theorem triangleProtector_centre_bad : ¬ Bisimplicial triangleProtector 6 :=
  not_bisimplicial_of_claw (show ClawAt triangleProtector 6 3 4 5 by decide)

/-- The sharpness of the bound of two on the protecting clique was
observed by Addario-Berry et al. (2008), Section 1. This version uses
the eight-vertex extension above, with exactly one eligible vertex.

Manuscript statement: `ex:protector-sharpness`. -/
theorem clique_size_three_fails :
    EvenHoleFree triangleProtector ∧
    triangleProtector.IsClique (↑({0,1,2} : Finset (Fin 8)) : Set (Fin 8)) ∧
    (↑({0,1,2} : Finset (Fin 8)) : Set (Fin 8)).ncard = 3 ∧
    antineighborhood triangleProtector
      (↑({0,1,2} : Finset (Fin 8)) : Set (Fin 8)) = {6} ∧
    ¬ ∃ v ∈ antineighborhood triangleProtector
      (↑({0,1,2} : Finset (Fin 8)) : Set (Fin 8)), Bisimplicial triangleProtector v := by
  have ha := anti_exact triangleProtector {0,1,2} {6} (by decide)
  refine ⟨triangleProtector_evenHoleFree,
    (cliqueTest_iff triangleProtector {0,1,2}).mp (by decide),?_,?_,?_⟩
  · rw [Set.ncard_coe_finset]
    decide
  · simpa using ha
  · apply no_protected_witness triangleProtector {0,1,2} {6} (by decide)
    intro v hv
    have he : v = 6 := Finset.mem_singleton.mp hv
    subst v
    exact triangleProtector_centre_bad

/-- If inducedness is dropped from the hole protector, a four-cycle
with chords is not a valid replacement. The same graph contains a
four-cycle on its K4, with the same bad sole eligible vertex.

Manuscript statement: `ex:protector-sharpness`. -/
theorem chorded_cycle_protector_fails :
    EvenHoleFree triangleProtector ∧
    triangleProtector.Adj 0 1 ∧ triangleProtector.Adj 1 2 ∧
    triangleProtector.Adj 2 7 ∧ triangleProtector.Adj 7 0 ∧
    triangleProtector.Adj 0 2 ∧
    antineighborhood triangleProtector
      (↑({0,1,2,7} : Finset (Fin 8)) : Set (Fin 8)) = {6} ∧
    ¬ ∃ v ∈ antineighborhood triangleProtector
      (↑({0,1,2,7} : Finset (Fin 8)) : Set (Fin 8)), Bisimplicial triangleProtector v := by
  have ha := anti_exact triangleProtector {0,1,2,7} {6} (by decide)
  refine ⟨triangleProtector_evenHoleFree,by decide,by decide,by decide,
    by decide,by decide,?_,?_⟩
  · simpa using ha
  · apply no_protected_witness triangleProtector {0,1,2,7} {6} (by decide)
    intro v hv
    have he : v = 6 := Finset.mem_singleton.mp hv
    subst v
    exact triangleProtector_centre_bad

/-- Petersen graph in the usual outer/inner pentagon labelling. -/
def petersen : SimpleGraph (Fin 10) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,0),
    (0,5),(1,6),(2,7),(3,8),(4,9),
    (5,7),(7,9),(9,6),(6,8),(8,5)]

instance : DecidableRel petersen.Adj := by
  unfold petersen
  infer_instance

/-- The Petersen graph is square-free. -/
theorem petersen_squareFree : SquareFree petersen := by
  unfold SquareFree
  decide

/-- The Petersen graph contains a six-vertex hole. -/
theorem petersen_even_hole :
    IsHoleOfLength petersen 6 (↑({0,1,5,6,7,9} : Finset (Fin 10)) : Set (Fin 10)) :=
  hole_of_ordering petersen 6 {0,1,5,6,7,9} ![0,1,6,9,7,5]
    (by decide) (by decide) (by decide) (by decide)

/-- No vertex of the Petersen graph is bisimplicial. -/
theorem petersen_none_bisimplicial (v : Fin 10) : ¬ Bisimplicial petersen v := by
  have h : ∀ w : Fin 10,
      ClawAt petersen w
        (![1,0,1,2,0,0,1,2,3,4] w)
        (![4,2,3,4,3,7,8,5,5,6] w)
        (![5,6,7,8,9,8,9,9,6,7] w) := by decide
  exact not_bisimplicial_of_claw (h v)

/-- Square-freeness alone does not imply Reed's conjecture.

Manuscript statement: `ex:ehf-sharpness`. -/
theorem squareFree_not_enough :
    SquareFree petersen ∧ ¬ EvenHoleFree petersen ∧
      ¬ ∃ v, Bisimplicial petersen v := by
  refine ⟨petersen_squareFree,?_,?_⟩
  · intro h
    exact h 3 (by decide) _ petersen_even_hole
  · rintro ⟨v,hv⟩
    exact petersen_none_bisimplicial v hv

/-- Even with a genuine nondominating edge, clique protection fails
if even-hole-freeness is weakened to square-freeness.

Manuscript statement: `ex:ehf-sharpness`. -/
theorem squareFree_edge_protection_fails :
    SquareFree petersen ∧ ¬ CliqueConclusion petersen := by
  refine ⟨petersen_squareFree,?_⟩
  intro h
  let Q : Finset (Fin 10) := {0,1}
  have hcl : petersen.IsClique (Q : Set (Fin 10)) :=
    (cliqueTest_iff petersen Q).mp (by
      change CliqueTest petersen {0,1}
      decide)
  have hc : (Q : Set (Fin 10)).ncard ≤ 2 := by
    rw [Set.ncard_coe_finset]
    change ({0,1} : Finset (Fin 10)).card ≤ 2
    decide
  have hnd : (antineighborhood petersen (Q : Set (Fin 10))).Nonempty := by
    rw [← anti_eq petersen Q]
    refine ⟨3,?_⟩
    change (3 : Fin 10) ∈ anti petersen {0,1}
    decide
  obtain ⟨v,_,hv⟩ := h (Q : Set (Fin 10)) hcl hc hnd
  exact petersen_none_bisimplicial v hv

/-- Disjoint pentagon and `K₃,₃`. The protecting hole is odd and the
antineighbourhood is nonempty, but no residual vertex is bisimplicial. -/
def pentagonAndK33 : SimpleGraph (Fin 11) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,0),
    (5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10)]

instance : DecidableRel pentagonAndK33.Adj := by
  unfold pentagonAndK33
  infer_instance

/-- The five-cycle of `pentagonAndK33` is a hole. -/
theorem pentagonAndK33_rim :
    IsHoleOfLength pentagonAndK33 5
      (↑({0,1,2,3,4} : Finset (Fin 11)) : Set (Fin 11)) :=
  hole_of_ordering pentagonAndK33 5 {0,1,2,3,4} ![0,1,2,3,4]
    (by decide) (by decide) (by decide) (by decide)

/-- Every vertex of `pentagonAndK33` with index at least five is not bisimplicial. -/
theorem pentagonAndK33_bad_residual (v : Fin 11) (hv : 5 ≤ v.val) :
    ¬ Bisimplicial pentagonAndK33 v := by
  by_cases h : v.val < 8
  · have ha : ∀ w : Fin 11, 5 ≤ w.val → w.val < 8 →
        ClawAt pentagonAndK33 w 8 9 10 := by decide
    exact not_bisimplicial_of_claw (ha v hv h)
  · have ha : ∀ w : Fin 11, 8 ≤ w.val →
        ClawAt pentagonAndK33 w 5 6 7 := by decide
    exact not_bisimplicial_of_claw (ha v (by omega))

/-- The odd-hole protector does not compensate for dropping EHF.

Manuscript statement: `ex:ehf-sharpness`. -/
theorem odd_hole_protection_without_EHF_fails :
    ¬ EvenHoleFree pentagonAndK33 ∧ ¬ HoleConclusion pentagonAndK33 := by
  constructor
  · intro h
    have h4 : IsHoleOfLength pentagonAndK33 4
        (↑({5,6,8,9} : Finset (Fin 11)) : Set (Fin 11)) :=
      hole_of_ordering pentagonAndK33 4 {5,6,8,9} ![5,8,6,9]
        (by decide) (by decide) (by decide) (by decide)
    exact h 2 (by decide) _ h4
  · intro h
    let Q : Finset (Fin 11) := {0,1,2,3,4}
    have ha : anti pentagonAndK33 Q = {5,6,7,8,9,10} := by
      change anti pentagonAndK33 {0,1,2,3,4} = {5,6,7,8,9,10}
      decide
    have hnd : (antineighborhood pentagonAndK33 (Q : Set (Fin 11))).Nonempty := by
      rw [anti_exact pentagonAndK33 Q _ ha]
      refine ⟨5,?_⟩
      change (5 : Fin 11) ∈ ({5,6,7,8,9,10} : Finset (Fin 11))
      decide
    apply no_protected_witness pentagonAndK33 Q _ ha
      (fun v hv => pentagonAndK33_bad_residual v
        ((by decide : ∀ w : Fin 11, w ∈ ({5,6,7,8,9,10} : Finset (Fin 11)) →
          5 ≤ w.val) v hv))
    exact h (Q : Set (Fin 11)) ⟨5,pentagonAndK33_rim⟩ hnd

/-- A genuine EHF hole may dominate the graph. The nonempty
antineighbourhood hypothesis cannot be omitted. -/
def pentagon : SimpleGraph (Fin 5) :=
  edgeGraph [(0,1),(1,2),(2,3),(3,4),(4,0)]

instance : DecidableRel pentagon.Adj := by
  unfold pentagon
  infer_instance

/-- Non-domination cannot be omitted from hole protection. -/
theorem dominating_hole_no_witness :
    EvenHoleFree pentagon ∧ IsHole pentagon Set.univ ∧
      ¬ ∃ v ∈ antineighborhood pentagon Set.univ, Bisimplicial pentagon v := by
  refine ⟨evenHoleFree_of_certificate pentagon (by decide),?_,?_⟩
  · refine ⟨5,?_⟩
    simpa using hole_of_ordering pentagon 5 Finset.univ id
      (by decide) (by decide) (by decide) (by decide)
  · rintro ⟨v,hv,_⟩
    exact hv.1 (Set.mem_univ v)

end EvenHoleFreeGraphs.Boundary
