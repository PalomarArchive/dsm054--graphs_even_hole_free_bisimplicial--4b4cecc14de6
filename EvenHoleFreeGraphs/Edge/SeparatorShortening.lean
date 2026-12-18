module

public import EvenHoleFreeGraphs.Edge.NeutralCut
public import EvenHoleFreeGraphs.Core.PathSplice

/-! Retain the common attachments contacting the chosen side.
All parity tests are on original vertices, using the omitted
left terminal path and the omitted common attachment. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Common attachments with a contact in the residual part of the opposite side
`separatorSide G x y c m F E`. -/
def separatorRetainedCommon (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Set V :=
  {z | z ∈ edgeCommon G x y ∧
    HasContact G z (separatorSide G x y c m F E ∩ edgeResidual G x y)}

/-- The retained join set: `y` together with the retained common attachments. -/
def separatorRetainedZ (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Set V :=
  insert y (separatorRetainedCommon G x y c m E F)

/-- Every retained common attachment misses the omitted side.
The support clique excludes its residual part, and uniform
incidence excludes its exclusive terminals. -/
theorem SeparatorCutData.retained_common_misses_left {x y c m : V} {E F : Set V}
    (K : SeparatorCutData G x y c m E F) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ v ∈ edgeResidual G x y, ¬ Bisimplicial G v)
    (hA : G.IsClique (edgeLeft G x y)) :
    Anticomplete G (separatorRetainedCommon G x y c m E F)
      (separatorSide G x y c m E F) := by
  intro z hz v hv hzv
  obtain ⟨w,hw,hzw⟩ := hz.2
  have hvw : v≠w := fun h =>
    Set.disjoint_left.mp K.separated.1 hv (h.symm ▸ hw.1)
  have hvM : v ∈ edgeResidual G x y := by
    rcases K.leftSubset hv with h|ha|hb
    · exact h
    · have hsub := (D.adjacent_common_support_strict hG hsmall hHole hbad
        hA ha hz.1 hzv.symm).1
      exact False.elim (K.separated.2 v hv w hw.1 (hsub ⟨hzw,hw.2⟩).1)
    · exact False.elim (Set.disjoint_left.mp K.separated.1 hv (K.rightTerminal hb))
  exact K.separated.2 v hv w hw.1
    (D.common_support_clique hG hsmall hHole hbad hz.1 ⟨hzv,hvM⟩ ⟨hzw,hw.2⟩ hvw)

/-- The retained set `separatorRetainedZ` is anticomplete to the omitted side. -/
theorem SeparatorCutData.retained_Z_misses_left {x y c m : V} {E F : Set V}
    (K : SeparatorCutData G x y c m E F) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ v ∈ edgeResidual G x y, ¬ Bisimplicial G v)
    (hA : G.IsClique (edgeLeft G x y)) :
    Anticomplete G (separatorRetainedZ G x y c m E F) (separatorSide G x y c m E F) := by
  intro z hz v hv had
  rcases hz with he|he
  · subst z
    rcases K.leftSubset hv with hm|ha|hb
    · exact (edgeResidual_data hm).2.2.2 had.symm
    · exact ha.2.2 had.symm
    · exact Set.disjoint_left.mp K.separated.1 hv (K.rightTerminal hb)
  · exact K.retained_common_misses_left D hG hsmall hHole hbad hA z he v hv had

omit [Fintype V] in
/-- The retained set `separatorRetainedZ` is a clique, given that
the common attachments form a clique. Thus the Z--Z shortening
condition on distinct nonadjacent endpoints is vacuous.

Manuscript proof: `thm:edge-induction`.
-/
theorem SeparatorCutData.retained_Z_clique {x y c m : V} {E F : Set V}
    (_K : SeparatorCutData G x y c m E F) (hC : G.IsClique (edgeCommon G x y)) :
    G.IsClique (separatorRetainedZ G x y c m E F) := by
  intro z hz w hw hne
  rcases hz with h|h <;> rcases hw with h'|h'
  · exact False.elim (hne (h.trans h'.symm))
  · exact h.symm ▸ h'.1.2.2.symm
  · exact h'.symm ▸ h.1.2.2
  · exact hC h.1 h'.1 hne

omit [Fintype V] in
/-- Retained vertices lie outside the exclusive join set. -/
theorem separatorRetainedZ_outside {x y c m z : V} {E F : Set V}
    (hz : z ∈ separatorRetainedZ G x y c m E F) :
    z ∉ edgeJoinOld G x y := by
  intro h
  rcases hz with he|he
  · exact (edgeJoinOld_avoids h).1 (Or.inr he)
  · exact (edgeJoinOld_avoids h).2 he.1

omit [Fintype V] in
/-- The pivot `c` is not among the retained set `separatorRetainedZ`. -/
theorem SeparatorCutData.omits_common {x y c m : V} {E F : Set V}
    (K : SeparatorCutData G x y c m E F)
    (P : SeparatorPivot G x y c m) :
    c ∉ separatorRetainedZ G x y c m E F := by
  rintro (h|h)
  · exact P.maximal.1.1.1 (Or.inr h)
  · obtain ⟨v,hv,hcv⟩ := h.2
    exact Set.disjoint_left.mp K.rightDisjoint (Or.inl ⟨hcv,hv.2⟩) hv.1

/-- The odd omitted bypass is the odd terminal path t-to-a,
followed by the edge a-x and the single edge x-z. Use one
clean edge join, in the direction required by shortening.

Manuscript proof: `thm:edge-induction`.
-/
theorem SeparatorPivot.shortening_bypass_forward {x y c m t z : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ v ∈ edgeResidual G x y, ¬ Bisimplicial G v)
    (hA : G.IsClique (edgeLeft G x y))
    (B : SeparatorSplit G x y c m E F) (K : SeparatorCutData G x y c m E F)
    (ht : t ∈ separatorTwoSided G x y c m E F)
    (hz : z ∈ separatorRetainedZ G x y c m E F)
    (htz : ¬ G.Adj t z) :
    ∃ Q : InducedPath G t z, Q.length%2=1 ∧ 2 ≤ Q.length ∧
      Q.interior ⊆ insert x (separatorSide G x y c m E F) := by
  obtain ⟨a,ha,L,hLo,hLI,hLS⟩ := P.left_terminal_path D hG hsmall hHole hbad B ht.1 ht.2.1
  have htM := ht.1.1.2
  have hLS' : L.support ⊆ insert t (separatorSide G x y c m E F) :=
    fun v hv => (hLS hv).elim Or.inl (fun h => Or.inr (Or.inl h))
  have hxz : G.Adj x z := by
    rcases hz with h|h
    · exact h.symm ▸ D.edge
    · exact h.1.2.1.symm
  obtain ⟨R,hRL,hRS⟩ := exists_adjacent_path hxz
  have hd : Disjoint L.support R.support := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    rw [hRS] at hw
    rcases hw with he|he
    · have hv' : x ∈ L.support := he ▸ hv
      rcases hLS' hv' with h|h
      · exact (edgeResidual_data htM).1 h.symm
      · exact (edgeJoinOld_avoids (K.leftSubset h)).1 (Or.inl rfl)
    · have hv' : z ∈ L.support := he ▸ hv
      rcases hLS' hv' with h|h
      · exact separatorRetainedZ_outside hz (Or.inl (h.symm ▸ htM))
      · exact separatorRetainedZ_outside hz (K.leftSubset h)
  have hcross : ∀ v ∈ L.support, ∀ w ∈ R.support,
      G.Adj v w ↔ v=a ∧ w=x := by
    intro v hv w hw
    rw [hRS] at hw
    constructor
    · intro had
      rcases hw with he|he
      · have h : G.Adj v x := he ▸ had
        rcases L.support_endpoint_or_interior hv with hv'|hv'|hv'
        · exact False.elim ((edgeResidual_data htM).2.2.1 (hv' ▸ h))
        · exact ⟨hv',he⟩
        · exact False.elim ((edgeResidual_data (hLI hv').2).2.2.1 h)
      · have h : G.Adj v z := he ▸ had
        rcases hLS' hv with hv'|hv'
        · exact False.elim (htz (hv' ▸ h))
        · exact False.elim (K.retained_Z_misses_left D hG hsmall hHole hbad hA z hz v hv' h.symm)
    · rintro ⟨rfl,rfl⟩
      exact ha.2.1
  obtain ⟨Q,hQL,hQS⟩ := join_induced_paths_at_edge L R hd hcross
  refine ⟨Q,by omega,by omega,?_⟩
  intro v hv
  have hvS : v ∈ Q.support := by
    obtain ⟨i,_,_,he⟩ := hv
    exact ⟨i,he⟩
  rw [hQS] at hvS
  rcases hvS with h|h
  · rcases hLS' h with he|he
    · exact False.elim (Q.interior_ne_left hv he)
    · exact Or.inr he
  · rw [hRS] at h
    rcases h with he|he
    · exact Or.inl he
    · exact False.elim (Q.interior_ne_right hv he)

/-- All three shortening tests are immediate from the
omitted bypass, the retained Z clique and the omitted c.

Manuscript proof: `thm:edge-induction`.
-/
theorem SeparatorPivot.shortening_parity {x y c m : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ v ∈ edgeResidual G x y, ¬ Bisimplicial G v)
    (hA : G.IsClique (edgeLeft G x y))
    (hC : G.IsClique (edgeCommon G x y))
    (B : SeparatorSplit G x y c m E F) (K : SeparatorCutData G x y c m E F)
    (hTZ : Anticomplete G (separatorTwoSided G x y c m E F)
      (separatorRetainedZ G x y c m E F)) :
    CliqueJoinParity G (separatorSide G x y c m F E)
      (supportIn G (edgeResidual G x y) c)
      (separatorTwoSided G x y c m E F) (separatorRetainedZ G x y c m E F) := by
  constructor
  · intro t ht z hz L hLI
    obtain ⟨R,hQo,hQL,hQI⟩ := P.shortening_bypass_forward D hG hsmall hHole hbad hA
      B K ht hz (hTZ t ht z hz)
    have hne : t≠z := fun h => separatorRetainedZ_outside hz (Or.inl (h ▸ ht.1.1.2))
    apply exterior_even_of_odd_bypass hG L R (L.two_le_length hne (hTZ t ht z hz))
      (by omega) ?_ ?_ (by omega)
    · apply Set.disjoint_left.mpr
      intro v hv hw
      rcases hQI hw with he|he
      · exact (edgeJoinOld_avoids (K.rightSubset (hLI hv))).1 (Or.inl he)
      · exact Set.disjoint_left.mp K.separated.1 he (hLI hv)
    · intro v hv w hw had
      rcases hQI hw with he|he
      · have h := K.rightSubset (hLI hv)
        rcases h with hm|ha|hb
        · exact (edgeResidual_data hm).2.2.1 (he ▸ had)
        · exact Set.disjoint_left.mp K.separated.1 (K.leftTerminal ha) (hLI hv)
        · exact hb.2.2 (he ▸ had)
      · exact K.separated.2 w he v (hLI hv) had.symm
  · intro z hz w hw hne hno L hLI
    exact False.elim (hno (K.retained_Z_clique hC hz hw hne))
  · intro s hs z hz hno L hLI
    have hne : s≠z := fun h => separatorRetainedZ_outside hz (Or.inl (h ▸ hs.2))
    have hcz : G.Adj c z := by
      rcases hz with he|he
      · exact he.symm ▸ P.maximal.1.1.2.2
      · have hcZ : c ∉ separatorRetainedZ G x y c m E F := K.omits_common P
        have hzZ : z ∈ separatorRetainedZ G x y c m E F := Or.inr he
        have hne' : c ≠ z := by
          intro h
          exact hcZ (Eq.mpr (congrArg
            (fun v : V => v ∈ separatorRetainedZ G x y c m E F) h) hzZ)
        exact hC P.maximal.1.1 he.1 hne'
    apply exterior_odd_of_common_neighbor hG L hne hno hs.1.symm hcz
    · intro h
      exact (edgeJoinOld_avoids (K.rightSubset (hLI h))).2 P.maximal.1.1
    · intro v hv hcv
      have h := K.rightSubset (hLI hv)
      rcases h with hm|ha|hb
      · exact Set.disjoint_left.mp K.rightDisjoint (Or.inl ⟨hcv,hm⟩) (hLI hv)
      · exact P.maximal.1.2.1 ⟨v,ha,hcv⟩
      · exact P.maximal.1.2.2 ⟨v,hb,hcv⟩

end EvenHoleFreeGraphs
