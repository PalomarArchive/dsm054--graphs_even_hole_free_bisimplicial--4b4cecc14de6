module

public import EvenHoleFreeGraphs.Construction.MarkerGraph
public import EvenHoleFreeGraphs.Construction.CliqueInterface

/-! Exact exterior-path tests for two adjacent markers. The classes are
read off the two neighbourhoods directly: exclusive parts are differences,
the common part is the intersection, and the residual part is the exterior. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {X : Type*} [Fintype X] {E : SimpleGraph X}

/-- The three sufficient conditions for adjoining two adjacent markers.
The double-marker condition includes exterior paths of length one. -/
structure TwoMarkerParity (E : SimpleGraph X) (N : Bool → Set X) : Prop where
  single : ∀ b : Bool, ∀ x ∈ N b, ∀ y ∈ N b, ¬ E.Adj x y →
    ∀ P : InducedPath E x y, 2 ≤ P.length →
      P.interior ⊆ (N b)ᶜ → P.length%2=1
  double : ∀ x ∈ N false \ N true, ∀ y ∈ N true \ N false,
    ∀ P : InducedPath E x y, P.interior ⊆ (N false ∪ N true)ᶜ →
      P.length%2=0

/-- A two-marker graph satisfying the parity conditions is even-hole-free. This is
an instance of the clique-interface criterion, which handles hole rotation. 

Manuscript statement: `lem:markers`.
-/
theorem twoMarker_evenHoleFree {N : Bool → Set X}
    (hE : EvenHoleFree E) (D : TwoMarkerParity E N) :
    EvenHoleFree (twoMarkerGraph E N) := by
  classical
  let J := twoMarkerGraph E N
  let K : Set (X ⊕ Bool) := Set.range Sum.inr
  have hK : J.IsClique K := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    change (⊤ : SimpleGraph Bool).Adj i j
    exact fun h => hne (congrArg Sum.inr h)
  have hold (z : X ⊕ Bool) (hz : z ∉ K) : ∃ x : X, z = Sum.inl x :=
    markerGraph_exterior_old z hz
  have hExt : EvenHoleFree (J.induce Kᶜ) :=
    markerGraph_exterior_evenHoleFree hE
  apply cliqueInterface_evenHoleFree hK hExt
  constructor
  · rintro _ ⟨t,rfl⟩ a b P hPS hL hta htb hmiss
    obtain ⟨x,rfl⟩ := hold a (hPS (P.mem_support_iff_index.mpr
      ⟨0,Nat.zero_le _,P.vertexAt_zero⟩))
    obtain ⟨y,rfl⟩ := hold b (hPS (P.mem_support_iff_index.mpr
      ⟨P.length,le_rfl,P.vertexAt_last⟩))
    obtain ⟨Q,hQL,_,hQI⟩ := markerGraph_exterior_path P
      (fun z hz => hold z (hPS hz))
    have hQ : 2 ≤ Q.length := by omega
    exact (show P.length%2=1 by
      rw [← hQL]
      exact D.single t x hta y htb (Q.endpoints_nonadjacent_of_two_le hQ)
        Q hQ (fun z hz => hmiss (Sum.inl z) (hQI z hz)))
  · rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ hne a b P hPS hL hleft hright
    obtain ⟨x,rfl⟩ := hold a (hPS (P.mem_support_iff_index.mpr
      ⟨0,Nat.zero_le _,P.vertexAt_zero⟩))
    obtain ⟨y,rfl⟩ := hold b (hPS (P.mem_support_iff_index.mpr
      ⟨P.length,le_rfl,P.vertexAt_last⟩))
    obtain ⟨Q,hQL,hQS,hQI⟩ := markerGraph_exterior_path P
      (fun z hz => hold z (hPS hz))
    have hxy : x ≠ y := Q.endpoints_ne_of_pos (by omega)
    have hxS := P.mem_support_iff_index.mpr ⟨0,Nat.zero_le _,P.vertexAt_zero⟩
    have hyS := P.mem_support_iff_index.mpr ⟨P.length,le_rfl,P.vertexAt_last⟩
    have hx : x ∈ N t \ N u :=
      ⟨(hleft _ hxS).2 rfl,fun h => hxy (Sum.inl.inj ((hright _ hxS).1 h))⟩
    have hy : y ∈ N u \ N t :=
      ⟨(hright _ hyS).2 rfl,fun h => hxy.symm (Sum.inl.inj ((hleft _ hyS).1 h))⟩
    have hI (z : X) (hz : z ∈ Q.interior) : z ∉ N t ∪ N u := by
      rintro (h|h)
      · exact Q.interior_ne_left hz (Sum.inl.inj
          ((hleft _ (hQS z (by obtain ⟨i,_,_,he⟩ := hz; exact ⟨i,he⟩))).1 h))
      · exact Q.interior_ne_right hz (Sum.inl.inj
          ((hright _ (hQS z (by obtain ⟨i,_,_,he⟩ := hz; exact ⟨i,he⟩))).1 h))
    cases t <;> cases u
    · exact False.elim (hne rfl)
    · have h := D.double x hx y hy Q hI
      omega
    · obtain ⟨R,hRL,hRI⟩ := Q.exists_reverse_with_interior
      have h := D.double y hy x hx R
        (fun z hz h => hI z (hRI hz) (h.elim Or.inr Or.inl))
      omega
    · exact False.elim (hne rfl)

end EvenHoleFreeGraphs
