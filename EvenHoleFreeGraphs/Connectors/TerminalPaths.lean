module

public import EvenHoleFreeGraphs.Core.FirstTargetPath

/-! Select a terminal-to-terminal induced path in a connected
region without passing through either terminal family internally. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A connected region meeting both disjoint terminal families
contains a connector with interior outside both families. -/
theorem connected_region_connector {E A B : Set V}
    (hE : CutConnected G E) (hAB : Disjoint A B)
    (ha : (E∩A).Nonempty) (hb : (E∩B).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ P : InducedPath G a b, P.interior ⊆ E\(A∪B) := by
  obtain ⟨a,haE,haA⟩ := ha
  obtain ⟨b,hbE,hbB⟩ := hb
  obtain ⟨P,hPS⟩ := exists_inducedPath_in_cutConnected hE haE hbE
  obtain ⟨b',hb',Q,_,hQI,_⟩ := P.first_target_prefix
    (fun h => Set.disjoint_left.mp hAB haA h) hbB
    (fun i _ _ => hPS (P.vertexAt_mem_support i))
  obtain ⟨R,_,hRI⟩ := Q.exists_reverse_with_interior
  have ha' : a ∈ E\B := ⟨haE,fun h => Set.disjoint_left.mp hAB haA h⟩
  obtain ⟨a',ha'',T,_,hTI,_⟩ := R.first_target_prefix
    (C:=E\B) (fun h => Set.disjoint_left.mp hAB h hb'.2) haA
    (by
      intro i hi hil
      by_cases he : i=R.length
      · rw [he,R.vertexAt_last]
        exact ha'
      · exact hQI (hRI (R.vertexAt_interior hi (by omega))))
  obtain ⟨L,_,hLI⟩ := T.exists_reverse_with_interior
  refine ⟨a',ha''.2,b',hb'.2,L,?_⟩
  intro z hz
  have h := hTI (hLI hz)
  exact ⟨h.1.1,fun h' => h'.elim h.2 h.1.2⟩

omit [Fintype V] in
/-- A clique is cut-connected. -/
theorem clique_cutConnected {K : Set V} (hK : G.IsClique K) :
    CutConnected G K := by
  intro R hhit hclosed z hz
  obtain ⟨w,hw,hwR⟩ := hhit
  by_cases he : w=z
  · exact he ▸ hwR
  · exact hclosed w ⟨hw,hwR⟩ z hz (hK hw hz he)

end EvenHoleFreeGraphs
