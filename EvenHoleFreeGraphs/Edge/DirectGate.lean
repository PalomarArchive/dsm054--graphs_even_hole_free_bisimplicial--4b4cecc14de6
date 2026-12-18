module

public import EvenHoleFreeGraphs.Edge.NoncliqueSupport

/-! Local gate incidence on the boundary of a region missing U,
as an application of gate activation. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A residual vertex outside U which contacts both U and a connected
region anticomplete to U is complete to U, provided the region
contacts a minus attachment. Apply gate activation through
`U ∪ {g} ∪ T`: the first interior vertex of a shortest connector lies
in U, so its gate, outside U and adjacent to U, must be g.

Manuscript statement: `lem:canonical-gate`.
-/
theorem EdgeCounterexampleData.local_gate_complete {x y b g : V} {T : Set V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hb : b ∈ edgeOppositeMinus G x y)
    (hTM : T ⊆ edgeResidual G x y) (hTc : CutConnected G T)
    (hd : Disjoint (edgeSupportUnion G x y) T)
    (hanti : Anticomplete G (edgeSupportUnion G x y) T)
    (hg : g ∈ edgeResidual G x y \ edgeSupportUnion G x y)
    (hgT : HasContact G g T) (hbT : HasContact G b T)
    (hgU : HasContact G g (edgeSupportUnion G x y)) :
    ∀ u ∈ edgeSupportUnion G x y, G.Adj g u := by
  classical
  obtain ⟨u,hu,hgu⟩ := hgU
  obtain ⟨a,ha,hua⟩ := hu.2
  let E : Set V := edgeSupportUnion G x y ∪ insert g T
  have hEM : E ⊆ edgeResidual G x y := by
    rintro t (ht|ht|ht)
    · exact ht.1
    · exact ht ▸ hg.1
    · exact hTM ht
  -- An admissible connector a,u,g,...,b through E exists.
  have hW : CutConnected G (insert u (insert g T)) :=
    (hTc.insert_contact hgT).insert_contact ⟨g,Or.inl rfl,hgu.symm⟩
  obtain ⟨t,ht,hbt⟩ := hbT
  obtain ⟨P₀,hP₀⟩ := exists_inducedPath_through hW ⟨u,Or.inl rfl,hua.symm⟩
    ⟨t,Or.inr (Or.inr ht),hbt⟩
  have hP₀E : P₀.interior ⊆ E := by
    intro z hz
    rcases hP₀ hz with hz|hz
    · exact Or.inl (hz ▸ hu)
    · exact Or.inr hz
  obtain ⟨a',ha',P,hPE,hmin⟩ := exists_joint_shortest_connector ⟨a,ha,P₀,hP₀E⟩
  let H := (D.fixedTail hG hHole hbad hb.1).restrict
    (show edgeNonuniversal G x y ⊆ edgeLeft G x y from fun _ h => h.1)
  have hall := H.gate_incidence_of_activation (squareFree_of_evenHoleFree hG) hEM
    (nonuniversalFamily_connected (squareFree_of_evenHoleFree hG))
    (fun c hc => D.effective c (edgeLeft_attachment hc.1))
    (fun _ hc => nonuniversalFamily_partner hc)
    (fun c hc _ hw => Or.inl (edgeSupport_subset_union hc hw)) ha' P hPE hmin
  have hL := P.two_le_length (H.refDistinct a' ha') (H.refMisses a' ha')
  -- The first interior vertex sees the start, so it lies in U.
  have h01 : G.Adj a' (P.vertexAt 1) := by
    have h := (P.vertexAt_adj_iff (Nat.zero_le _) (by omega : 1 ≤ P.length)).2 (Or.inl rfl)
    rwa [P.vertexAt_zero] at h
  have h1U : P.vertexAt 1 ∈ edgeSupportUnion G x y := by
    rcases hPE (P.vertexAt_interior (i:=1) (by omega) (by omega)) with h|h|h
    · exact h
    · exact False.elim (hg.2 ⟨hg.1,a',ha',h ▸ h01.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hd ⟨hTM h,a',ha',h01.symm⟩ h)
  have h12 : G.Adj (P.vertexAt 1) (P.vertexAt 2) :=
    (P.vertexAt_adj_iff (by omega) hL).2 (Or.inl rfl)
  -- The gate is outside U and sees U, so it is g.
  have hgate : P.vertexAt 2 = g := by
    by_cases h2 : P.length = 2
    · have hb2 : P.vertexAt 2 = b := by rw [← h2]; exact P.vertexAt_last
      rw [hb2] at h12
      exact False.elim (hb.2 _ h1U h12.symm)
    rcases hPE (P.vertexAt_interior (i:=2) (by omega) (by omega)) with h|h|h
    · obtain ⟨c,hc,hc2⟩ := h.2
      exact False.elim ((hall c hc _ ⟨hc2.symm,h.1⟩ 2 le_rfl hL).1 rfl)
    · exact h
    · exact False.elim (hanti _ h1U _ h h12)
  intro w hw
  obtain ⟨c,hc,hwc⟩ := hw.2
  have h := (hall c hc w ⟨hwc.symm,hw.1⟩ 2 le_rfl hL).2.2 rfl
  rw [hgate] at h
  exact h.symm

end EvenHoleFreeGraphs
