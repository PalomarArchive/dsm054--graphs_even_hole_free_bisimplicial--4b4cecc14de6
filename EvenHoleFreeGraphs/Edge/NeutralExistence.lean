module

public import EvenHoleFreeGraphs.Edge.CompatibleClean
public import EvenHoleFreeGraphs.Core.PathReversal
public import EvenHoleFreeGraphs.Induction.JoinRestriction
public import EvenHoleFreeGraphs.Core.InducedPathLift
public import EvenHoleFreeGraphs.Core.CardinalityExtrema

/-! The exclusive join used to obtain a neutral common attachment. The smaller graph is defined only on M ∪ A ∪ B.
Its covering argument uses exclusive-connector domination and
square exclusion directly in the original graph. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The exclusive join set: the residual together with both exclusive families. -/
def edgeJoinOld (G : SimpleGraph V) (x y : V) : Set V :=
  edgeResidual G x y ∪ (edgeLeft G x y ∪ edgeLeft G y x)

omit [Fintype V] in
/-- Vertices of the exclusive join set avoid `x`, `y` and the common attachments. -/
theorem edgeJoinOld_avoids {x y z : V} (hz : z ∈ edgeJoinOld G x y) :
    z ∉ ({x,y} : Set V) ∧ z ∉ edgeCommon G x y := by
  rcases hz with hm|ha|hb
  · exact ⟨hm.1,fun h => (edgeResidual_data hm).2.2.1 h.2.1⟩
  · exact ⟨ha.1,fun h => ha.2.2 h.2.2⟩
  · exact ⟨(edgeRight_attachment hb).1,fun h => hb.2.2 h.2.1⟩

omit [Fintype V] in
/-- The residual is disjoint from the two exclusive families. -/
theorem edge_residual_exclusive_disjoint (x y : V) :
    Disjoint (edgeResidual G x y) (edgeLeft G x y ∪ edgeLeft G y x) := by
  apply Set.disjoint_left.mpr
  intro m hm h
  rcases h with ha|hb
  · exact (edgeResidual_data hm).2.2.1 ha.2.1
  · exact (edgeResidual_data hm).2.2.2 hb.2.1

/-- The clique-join graph on the exclusive join set, with the two exclusive families as the joined classes. -/
def exclusiveJoinGraph (G : SimpleGraph V) (x y : V) :
    SimpleGraph (edgeJoinOld G x y) :=
  cliqueJoinGraph (G.induce (edgeJoinOld G x y))
    (Subtype.val ⁻¹' edgeLeft G x y) (Subtype.val ⁻¹' edgeLeft G y x)
    (Set.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp
      (edge_exclusive_disjoint (G:=G) x y) ha hb))

/-- The exclusive join graph is even-hole-free under the counterexample hypotheses.

Manuscript proof: `lem:neutral-existence`.
-/
theorem EdgeCounterexampleData.exclusiveJoin_evenHoleFree {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    EvenHoleFree (exclusiveJoinGraph G x y) := by
  classical
  let S := edgeJoinOld G x y
  let : Fintype S := Fintype.ofFinite S
  let A : Set S := Subtype.val ⁻¹' edgeLeft G x y
  let B : Set S := Subtype.val ⁻¹' edgeLeft G y x
  let M : Set S := Subtype.val ⁻¹' edgeResidual G x y
  have hd : CliqueJoinData (G.induce S) M ∅ A B := by
    refine ⟨?_,?_,by simp,by simp,?_,?_,?_⟩
    · intro z
      rcases z.property with hm|ha|hb
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr hb))
    · apply Set.disjoint_left.mpr
      intro z hm hz
      rcases hz with (h|ha)|hb
      · exact h
      · exact Set.disjoint_left.mp (edge_residual_exclusive_disjoint (G:=G) x y) hm (Or.inl ha)
      · exact Set.disjoint_left.mp (edge_residual_exclusive_disjoint (G:=G) x y) hm (Or.inr hb)
    · exact Set.disjoint_left.mpr (fun z ha hb =>
        Set.disjoint_left.mp (edge_exclusive_disjoint (G:=G) x y) ha hb)
    · intro a ha b hb hne
      exact hA (ha.resolve_left (by simp)) (hb.resolve_left (by simp))
        (fun h => hne (Subtype.ext h))
    · exact fun a ha b hb => edge_exclusive_anticomplete
        (squareFree_of_evenHoleFree hG) D.edge a ha b hb
  have hp : CliqueJoinParity (G.induce S) M ∅ A B := by
    constructor
    · intro a ha b hb P hP
      exact (exclusive_connector_rule hG hHole D.edge hbad hb a ha
        P.liftInduced (P.liftInduced_subset hP)).1
    · intro b hb c hc hne hno P hP
      exact False.elim (hno (hB hb hc (fun h => hne (Subtype.ext h))))
    · intro s hs
      exact False.elim hs
  exact cliqueJoin_evenHoleFree (evenHoleFree_induce hG S) hd hp

/-- Cover the intersection of the total exclusive support unions
by one pair. Minimize the number of left contacts of a representative.
A representative missing both selected endpoints must see the
minimizer by two-edge domination. Square exclusion forces its
left contact set to be a proper subset, contradicting minimality.

Manuscript proof: `lem:neutral-existence`.
-/
theorem EdgeCounterexampleData.cover_overlap {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (_hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    ∃ d ∈ edgeLeft G x y, ∃ e ∈ edgeLeft G y x,
      ∀ m ∈ edgeTotalSupport G x y ∩ edgeTotalSupport G y x,
        G.Adj m d ∨ G.Adj m e := by
  classical
  let A := edgeLeft G x y
  let W := edgeTotalSupport G x y ∩ edgeTotalSupport G y x
  by_cases hn : W.toFinset.Nonempty
  · obtain ⟨f,hf,hmin⟩ := exists_ncard_min_member hn (supportIn G A)
    have hf' : f ∈ W := Set.mem_toFinset.mp hf
    have hfM : f ∈ edgeResidual G x y := hf'.1.1
    obtain ⟨d,hd,hfd⟩ := hf'.1.2
    obtain ⟨e,he,hfe⟩ := hf'.2.2
    refine ⟨d,hd,e,he,?_⟩
    intro m hm
    by_contra h
    have hmd : ¬ G.Adj m d := fun ha => h (Or.inl ha)
    have hme : ¬ G.Adj m e := fun ha => h (Or.inr ha)
    have hmM : m ∈ edgeResidual G x y := hm.1.1
    have hmf : G.Adj m f := by
      rcases exclusive_two_edge_dominates hG hHole D.edge hbad
          hd he hfM hfd.symm hfe m hmM with heq|ha|ha|ha
      · exact False.elim (hmd (heq.symm ▸ hfd))
      · exact False.elim (hmd ha)
      · exact ha
      · exact False.elim (hme ha)
    have hsub : supportIn G A m ⊆ supportIn G A f := by
      intro z hz
      by_contra hz'
      exact squareFree_of_evenHoleFree hG f m z d
        (fun heq => attachment_outside_residual (edgeLeft_attachment hz.2) (heq ▸ hfM))
        (fun heq => attachment_outside_residual (edgeLeft_attachment hd) (heq ▸ hmM))
        hmf.symm hz.1 (hA hz.2 hd (fun heq => hmd (heq ▸ hz.1))) hfd.symm
        (fun ha => hz' ⟨ha,hz.2⟩) hmd
    have hstrict : supportIn G A m ⊂ supportIn G A f :=
      ⟨hsub,fun h' => hmd (h' ⟨hfd,hd⟩).1⟩
    exact (not_lt_of_ge (hmin m (Set.mem_toFinset.mpr hm)))
      (Set.ncard_lt_ncard hstrict)
  · obtain ⟨d,hd⟩ := D.leftNonempty
    obtain ⟨e,he⟩ := D.rightNonempty
    refine ⟨d,hd,e,he,?_⟩
    intro m hm
    exact False.elim (hn ⟨m,Set.mem_toFinset.mpr hm⟩)

/-- Maximal extension preserves the overlap cover and absorbs all
oriented common supports.

Manuscript proof: `lem:neutral-existence`.
-/
theorem EdgeCounterexampleData.maximal_cover_pair {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    ∃ d e, MaximalExclusiveSupport G x y d ∧ MaximalExclusiveSupport G y x e ∧
      (∀ m ∈ edgeTotalSupport G x y ∩ edgeTotalSupport G y x,
        G.Adj m d ∨ G.Adj m e) ∧
      (∀ c ∈ edgeCommon G x y, c ∉ edgeCommonNeutral G x y →
        ∀ m ∈ supportIn G (edgeResidual G x y) c, G.Adj m d ∨ G.Adj m e) := by
  classical
  obtain ⟨a,ha,b,hb,hcover⟩ := D.cover_overlap hG hHole hA hB hbad
  obtain ⟨d,hd,had⟩ := exists_maximal_exclusive_extension ha
  obtain ⟨e,he,hbe⟩ := exists_maximal_exclusive_extension hb
  have eq := edgeResidual_symm (G:=G) x y
  refine ⟨d,e,hd,he,?_,?_⟩
  · intro m hm
    rcases hcover m hm with h|h
    · exact Or.inl (had ⟨h.symm,hm.1.1⟩).1.symm
    · exact Or.inr (hbe ⟨h.symm,hm.2.1⟩).1.symm
  · intro c hc hn m hm
    rcases D.common_orientation hG hsmall hHole hA hB hbad hc with h|h|h
    · exact Or.inl ((D.maximal_exclusive_contains_oriented hG hsmall hHole
        hA hB hbad h.1 hd hm).1.symm)
    · exact Or.inr ((D.symm_data.maximal_exclusive_contains_oriented hG hsmall hHole
        hB hA (fun z hz => hbad z (eq.symm ▸ hz)) h.1 he ⟨hm.1,eq ▸ hm.2⟩).1.symm)
    · exact False.elim (hn h.1)

/-- The exclusive join supplies a residual witness which must
contact a neutral common attachment, or its whole neighbourhood
would lift unchanged.

Manuscript statement: `lem:neutral-existence`.
-/
theorem EdgeCounterexampleData.neutral_nonempty {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hA : G.IsClique (edgeLeft G x y)) (hB : G.IsClique (edgeLeft G y x))
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m) :
    (edgeCommonNeutral G x y).Nonempty := by
  classical
  by_contra hneutral
  let U := edgeJoinOld G x y
  let M := edgeResidual G x y
  let A := edgeLeft G x y
  let B := edgeLeft G y x
  obtain ⟨d,e,hd,he,hcover,hcommon⟩ := D.maximal_cover_pair hG hsmall hHole hA hB hbad
  have hAB : Disjoint A B := edge_exclusive_disjoint x y
  have hJ : EvenHoleFree (joinRestriction G U A B hAB) :=
    D.exclusiveJoin_evenHoleFree hG hHole hA hB hbad
  have hU : U ⊆ M ∪ ((∅ : Set V) ∪ (A ∪ B)) := by
    intro z hz
    exact hz.elim Or.inl (fun h => Or.inr (Or.inr h))
  have hproper : ∃ z, z ∉ U :=
    ⟨x,fun h => (edgeJoinOld_avoids h).1 (Or.inl rfl)⟩
  obtain ⟨q,hq,hqn⟩ := Set.not_subset.mp
    (D.no_covering_pair hG hsmall hHole hA hB hbad hd.1 he.1)
  have hnd : ∃ q ∈ U ∩ M, ¬ G.Adj q d ∧ ¬ G.Adj q e :=
    ⟨q,⟨Or.inl hq,hq⟩,fun h => hqn (Or.inl ⟨h.symm,hq⟩),
      fun h => hqn (Or.inr ⟨h.symm,hq⟩)⟩
  have hfull (v : V) (hv : v ∈ M) (hvd : ¬ G.Adj v d)
      (hve : ¬ G.Adj v e) : G.neighborSet v ⊆ U := by
    intro z hz
    have hzQ : z ∉ ({x,y} : Set V) := fun h => hv.2 z h hz
    rcases edge_exterior_cases hzQ with hm|ha|hb|hc
    · exact Or.inl hm
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr hb)
    · have hn : z ∉ edgeCommonNeutral G x y := fun h => hneutral ⟨z,h⟩
      exact False.elim ((hcommon z hc hn v ⟨hz.symm,hv⟩).elim hvd hve)
  have hsafe (v : V) (hv : v ∈ M) (hvd : ¬ G.Adj v d)
      (hve : ¬ G.Adj v e) : ¬ (HasContact G v A ∧ HasContact G v B) := by
    rintro ⟨ha,hb⟩
    exact (hcover v ⟨⟨hv,ha⟩,⟨edgeResidual_symm (G:=G) x y ▸ hv,hb⟩⟩).elim hvd hve
  obtain ⟨v,hv,_,_,hgood⟩ := exists_bisimplicial_of_safe_join
    (S:=(∅ : Set V)) hsmall hJ hproper hU
    (edge_residual_exclusive_disjoint x y)
    (by simpa using hA : G.IsClique ((∅ : Set V) ∪ A))
    hd.1 he.1 (Or.inr (Or.inl hd.1)) (Or.inr (Or.inr he.1))
    hnd hfull hsafe
  exact hbad v hv hgood

end EvenHoleFreeGraphs
