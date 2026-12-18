module

public import EvenHoleFreeGraphs.Construction.CliqueJoin

/-! Transfer paths across a complete join, or remove one endpoint.
The shifted path has no interior vertex on the opposite join side.
This isolates the only new-edge case in the second marker test. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- No added edge occurs on a path of length at least two whose
interior misses both sides of the join. -/
theorem cliqueJoin_path_original {T Z : Set V} (hd : Disjoint T Z)
    {a b : V} (P : InducedPath (cliqueJoinGraph G T Z hd) a b)
    (hp : 2≤P.length)
    (hI : ∀ u∈P.interior, u∉T ∧ u∉Z) :
    ∃ Q : InducedPath G a b, Q.length=P.length ∧ Q.interior=P.interior := by
  have hno := P.endpoints_nonadjacent_of_two_le hp
  have hends (u : V) (hu : u∈P.support) (hm : u∈T ∨ u∈Z) :
      u=a ∨ u=b := by
    rcases P.support_endpoint_or_interior hu with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hm.elim (hI u h).1 (hI u h).2)
  obtain ⟨Q,hQL,_,hQI⟩ := P.transfer_same_support (G := G) (by
    intro u hu v hv
    constructor
    · exact Or.inl
    · rintro (h|h|h)
      · exact h
      · rcases hends u hu (Or.inl h.1) with he|he <;>
          rcases hends v hv (Or.inr h.2) with he'|he'
        · exact False.elim (Set.disjoint_left.mp hd (he ▸ h.1) (he' ▸ h.2))
        · exact False.elim (hno (Or.inr (Or.inl ⟨he ▸ h.1,he' ▸ h.2⟩)))
        · exact False.elim (hno (Or.inr (Or.inr ⟨he' ▸ h.2,he ▸ h.1⟩)))
        · exact False.elim (Set.disjoint_left.mp hd (he ▸ h.1) (he' ▸ h.2))
      · rcases hends u hu (Or.inr h.1) with he|he <;>
          rcases hends v hv (Or.inl h.2) with he'|he'
        · exact False.elim (Set.disjoint_left.mp hd (he' ▸ h.2) (he ▸ h.1))
        · exact False.elim (hno (Or.inr (Or.inr ⟨he ▸ h.1,he' ▸ h.2⟩)))
        · exact False.elim (hno (Or.inr (Or.inl ⟨he' ▸ h.2,he ▸ h.1⟩)))
        · exact False.elim (Set.disjoint_left.mp hd (he' ▸ h.2) (he ▸ h.1)))
  exact ⟨Q,hQL,hQI⟩

omit [Fintype V] in
/-- If the join's T side is absent from the interior and final
endpoint, either the entire path is original, or its first edge
can be discarded. In the latter case the suffix starts in Z,
is original, and has no Z vertex in its interior. -/
theorem cliqueJoin_path_original_or_shift {T Z : Set V} (hd : Disjoint T Z)
    {a b : V} (P : InducedPath (cliqueJoinGraph G T Z hd) a b)
    (hp : 2≤P.length) (hb : b∉T)
    (hI : ∀ u∈P.interior, u∉T) :
    (∃ Q : InducedPath G a b, Q.length=P.length ∧ Q.interior=P.interior) ∨
    (∃ z∈Z, ∃ Q : InducedPath G z b, Q.length+1=P.length ∧
      Q.interior⊆P.interior\Z) := by
  classical
  let J := cliqueJoinGraph G T Z hd
  have hT (u : V) (hu : u∈P.support) (huT : u∈T) : u=a := by
    rcases P.support_endpoint_or_interior hu with he|he|he
    · exact he
    · exact False.elim (hb (he ▸ huT))
    · exact False.elim (hI u he huT)
  by_cases hshift : a∈T ∧ P.vertexAt 1∈Z
  · obtain ⟨Q,hQL,hQS,haQ⟩ := P.exists_suffix_omitting_start (by omega)
    have hQT (u : V) (hu : u∈Q.support) : u∉T :=
      fun h => haQ ((hT u (hQS hu) h) ▸ hu)
    obtain ⟨W,hWL,_,hWI⟩ := Q.transfer_same_support (G := G) (by
      intro u hu v hv
      constructor
      · exact Or.inl
      · rintro (h|h|h)
        · exact h
        · exact False.elim (hQT u hu h.1)
        · exact False.elim (hQT v hv h.2))
    refine Or.inr ⟨P.vertexAt 1,hshift.2,W,by omega,?_⟩
    intro u hu
    rw [hWI] at hu
    have huQ : u∈Q.support := by
      obtain ⟨i,_,_,he⟩ := hu
      exact ⟨i,he⟩
    have huP := hQS huQ
    have huI : u∈P.interior := by
      rcases P.support_endpoint_or_interior huP with he|he|he
      · exact False.elim (haQ (he ▸ huQ))
      · exact False.elim (Q.interior_ne_right hu he)
      · exact he
    refine ⟨huI,?_⟩
    intro huZ
    have hau : J.Adj a u := Or.inr (Or.inl ⟨hshift.1,huZ⟩)
    exact Q.interior_ne_left hu (P.first_neighbor_of_support huP hau)
  · have hnoNew (u v : V) (hu : u∈P.support) (hv : v∈P.support)
        (huT : u∈T) (hvZ : v∈Z) : False := by
      have he := hT u hu huT
      subst u
      have hav : J.Adj a v := Or.inr (Or.inl ⟨huT,hvZ⟩)
      exact hshift ⟨huT,(P.first_neighbor_of_support hv hav) ▸ hvZ⟩
    obtain ⟨Q,hQL,_,hQI⟩ := P.transfer_same_support (G := G) (by
      intro u hu v hv
      constructor
      · exact Or.inl
      · rintro (h|h|h)
        · exact h
        · exact False.elim (hnoNew u v hu hv h.1 h.2)
        · exact False.elim (hnoNew v u hv hu h.2 h.1))
    exact Or.inl ⟨Q,hQL,hQI⟩

end EvenHoleFreeGraphs
