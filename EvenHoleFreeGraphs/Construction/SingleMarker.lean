module

public import EvenHoleFreeGraphs.Construction.MarkerGraph
public import EvenHoleFreeGraphs.Construction.CliqueInterface

/-! The singleton case of the clique-interface parity criterion.
The sole obligation is odd parity of exterior paths. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {X : Type u} [Fintype X]

/-- A single marker is safe if every induced exterior path between
its nonadjacent neighbours has odd length.

Manuscript statement: `cor:single-marker`.
-/
theorem oneMarker_evenHoleFree_of_lift
    {E : SimpleGraph X} {N : Set X} (hE : EvenHoleFree E)
    (hlift : ∀ s∈N, ∀ t∈N, ¬ E.Adj s t →
      ∀ P : InducedPath E s t, 2 ≤ P.length → P.interior ⊆ Nᶜ →
        P.length%2=1) : EvenHoleFree (oneMarkerGraph E N) := by
  classical
  let J := oneMarkerGraph E N
  let K : Set (X ⊕ Unit) := Set.range Sum.inr
  have hK : J.IsClique K := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact False.elim (hne (congrArg Sum.inr (Subsingleton.elim i j)))
  have hExt : EvenHoleFree (J.induce Kᶜ) :=
    markerGraph_exterior_evenHoleFree hE
  apply cliqueInterface_evenHoleFree hK hExt
  constructor
  · rintro _ ⟨t,rfl⟩ a b P hPS hL hta htb hmiss
    obtain ⟨x,rfl⟩ := markerGraph_exterior_old a (hPS (P.mem_support_iff_index.mpr
      ⟨0,Nat.zero_le _,P.vertexAt_zero⟩))
    obtain ⟨y,rfl⟩ := markerGraph_exterior_old b (hPS (P.mem_support_iff_index.mpr
      ⟨P.length,le_rfl,P.vertexAt_last⟩))
    obtain ⟨Q,hQL,_,hQI⟩ := markerGraph_exterior_path P
      (fun z hz => markerGraph_exterior_old z (hPS hz))
    have hQ : 2 ≤ Q.length := by omega
    rw [← hQL]
    exact hlift x hta y htb (Q.endpoints_nonadjacent_of_two_le hQ)
      Q hQ (fun z hz => hmiss (Sum.inl z) (hQI z hz))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact False.elim (hne (congrArg Sum.inr (Subsingleton.elim i j)))

end EvenHoleFreeGraphs
