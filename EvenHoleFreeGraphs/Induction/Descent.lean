module

public import EvenHoleFreeGraphs.Core.NeighborhoodDomination
public import EvenHoleFreeGraphs.Core.ResidualComponents
public import EvenHoleFreeGraphs.Core.Attachments
public import EvenHoleFreeGraphs.Core.FiveWheel

/-! Descent in a counterexample. A five-wheel at a bad vertex yields a neighbour
with strictly smaller closed neighbourhood, using only smaller-order protection. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- In a counterexample with a nonempty connected protector, the
antineighbourhood of each bad residual vertex is connected. Otherwise
a component missing the protector is contained in the bad residual,
and smaller-order singleton protection gives a contradiction. -/
theorem residual_star_connected_of_counterexample {Q : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQn : Q.Nonempty) (hQc : CutConnected G Q)
    (hbad : ∀ w ∈ antineighborhood G Q, ¬ Bisimplicial G w)
    {m : V} (hm : m ∈ antineighborhood G Q) :
    CutConnected G (antineighborhood G ({m} : Set V)) := by
  classical
  let E := antineighborhood G ({m} : Set V)
  have hQE : Q ⊆ E := by
    intro q hq
    refine ⟨fun he => hm.1 (he ▸ hq),?_⟩
    intro t ht ha
    have he : t = m := ht
    exact hm.2 q hq (he ▸ ha.symm)
  obtain ⟨C,hC,hCc,hQC⟩ := exists_protected_component_containing hQn hQc hQE
  have hEC : E ⊆ C := by
    intro x hx
    by_contra hno
    obtain ⟨D,hD,hDc,hxD⟩ := exists_protected_component hx
    have hd : Disjoint C D :=
      protected_components_disjoint hC hDc hD.subset hxD hno
    have hDM : D ⊆ antineighborhood G Q := by
      intro d hdD
      have hdC : d ∉ C := fun h => Set.disjoint_left.mp hd h hdD
      refine ⟨fun h => hdC (hQC h),?_⟩
      intro q hq hdq
      exact hdC (hC.closed q (hQC hq) d (hD.subset hdD) hdq.symm)
    obtain ⟨q,hq⟩ := hQn
    have hother : (E \ D).Nonempty :=
      ⟨q,hQE hq,fun h => Set.disjoint_left.mp hd (hQC hq) h⟩
    obtain ⟨w,hw,hgood⟩ := hD.exists_bisimplicial_smaller hG hsmall
      (by simp : G.IsClique ({m} : Set V)) (by simp) hother
    exact hbad w (hDM hw) hgood
  have he : C = E := Set.Subset.antisymm hC.subset hEC
  exact Eq.mp (congrArg (CutConnected G) he) hCc

/-- A five-wheel in a vertex with connected star residual supplies
a neighbour with strictly smaller closed neighbourhood. -/
theorem fiveWheel_closed_descent {m : V} (hG : EvenHoleFree G)
    (hconn : CutConnected G (antineighborhood G ({m} : Set V)))
    (hwheel : HasFiveWheel G m) :
    ∃ w, G.Adj m w ∧ closedNeighborhood G w ⊂ closedNeighborhood G m := by
  classical
  obtain ⟨H,⟨_,f,hf,ha⟩,hH⟩ := hwheel
  let F : FiveWheelFrame G m := {
    vertex := f
    adjacent := fun i => hH (hf ▸ (show f i ∈ Set.range f from ⟨i,rfl⟩))
    adj_iff := ha
  }
  let E := antineighborhood G ({m} : Set V)
  have hc := F.no_four_contacts_by_parity hG
    (show E ⊆ antineighborhood G ({m} : Set V) from Set.Subset.rfl) hconn
  have hmiss : ∃ i : Fin 5, ¬ HasContact G (F.vertex i) E := by
    by_contra hn
    push Not at hn
    have hall : F.labels E = Finset.univ :=
      Finset.eq_univ_of_forall fun i => F.mem_labels.mpr (hn i)
    rw [hall] at hc
    simp at hc
  obtain ⟨i,hi⟩ := hmiss
  refine ⟨F.vertex i,F.adjacent i,?_⟩
  have hsub : closedNeighborhood G (F.vertex i) ⊆ closedNeighborhood G m := by
    intro t ht
    rcases ht with he | ht
    · exact Or.inr (he.symm ▸ F.adjacent i)
    · by_contra hn
      exact hi ⟨t,mem_antineighborhood_singleton_iff.mpr hn,ht⟩
  refine ⟨hsub,?_⟩
  intro hrev
  have hnon : ∀ j : Fin 5, j ≠ j+2 ∧
      ¬ (SimpleGraph.cycleGraph 5).Adj j (j+2) := by decide
  have ht : F.vertex (i+2) ∈ closedNeighborhood G (F.vertex i) :=
    hrev (Or.inr (F.adjacent (i+2)))
  rcases ht with he | he
  · exact (hnon i).1 (F.vertex.injective he.symm)
  · exact (hnon i).2 ((F.adj_iff i (i+2)).1 he)

omit [Fintype V] in
/-- If `m` lies in the antineighbourhood of `Q` and the closed neighbourhood of
`w` is contained in that of `m`, then `w` also lies in the antineighbourhood of `Q`. -/
theorem residual_of_closed_subset {Q : Set V} {w m : V}
    (hm : m ∈ antineighborhood G Q)
    (hsub : closedNeighborhood G w ⊆ closedNeighborhood G m) :
    w ∈ antineighborhood G Q := by
  have hmiss (q : V) (hq : q ∈ Q) : q ∉ closedNeighborhood G m := by
    rintro (he | ha)
    · exact hm.1 (he ▸ hq)
    · exact hm.2 q hq ha
  refine ⟨?_,?_⟩
  · intro hw
    exact hmiss w hw (hsub (Or.inl rfl))
  · intro q hq ha
    exact hmiss q hq (hsub (Or.inr ha))

/-- Manuscript statement: `lem:descent`.
-/
theorem fiveWheel_descent_in_counterexample {Q : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQn : Q.Nonempty) (hQc : CutConnected G Q)
    (hbad : ∀ w ∈ antineighborhood G Q, ¬ Bisimplicial G w)
    {m : V} (hm : m ∈ antineighborhood G Q) (hwheel : HasFiveWheel G m) :
    ∃ w ∈ antineighborhood G Q, G.Adj m w ∧
      closedNeighborhood G w ⊂ closedNeighborhood G m := by
  obtain ⟨w,ha,hsub⟩ := fiveWheel_closed_descent hG
    (residual_star_connected_of_counterexample hG hsmall hQn hQc hbad hm) hwheel
  exact ⟨w,residual_of_closed_subset hm hsub.1,ha,hsub⟩

end EvenHoleFreeGraphs
