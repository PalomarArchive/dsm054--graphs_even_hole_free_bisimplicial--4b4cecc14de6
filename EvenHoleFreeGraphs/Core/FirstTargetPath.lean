module

public import EvenHoleFreeGraphs.Core.IndexedConnector

/-! Stop an induced path at its first target, and prepend an
external vertex with no further contact. The latter returns
the interior and support information needed for parity arguments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Find the first target along a path whose positive vertices
belong to a prescribed set. The initial vertex is not a target. -/
theorem InducedPath.first_target_prefix {a b : V} (P : InducedPath G a b)
    {C T : Set V} (ha : a ∉ T) (hb : b ∈ T)
    (hC : ∀ i, 0 < i → i ≤ P.length → P.vertexAt i ∈ C) :
    ∃ t ∈ C∩T, ∃ Q : InducedPath G a t,
      1 ≤ Q.length ∧ Q.interior ⊆ C\T ∧ Q.support ⊆ insert a C := by
  classical
  let F (i : ℕ) := i ≤ P.length ∧ P.vertexAt i ∈ T
  have hex : ∃ i, F i := ⟨P.length,le_rfl,P.vertexAt_last.symm ▸ hb⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra hn
    have he : j=0 := by omega
    have ht : P.vertexAt j ∈ T := hj.2
    rw [he,P.vertexAt_zero] at ht
    exact ha ht
  have hmin (i : ℕ) (hi : i < j) : P.vertexAt i ∉ T := by
    intro ht
    have h := Nat.find_min' hex (show F i from ⟨by have := hj.1; omega,ht⟩)
    change j ≤ i at h
    omega
  obtain ⟨Q,hQL,hQS⟩ := P.exists_reindexed_subpath_precise j id
    (by intro i hi; exact hi.trans hj.1)
    (by intro i hi k hk he; exact he)
    (by intro i hi k hk; rfl)
    P.vertexAt_zero rfl
  refine ⟨P.vertexAt j,⟨hC j hjpos hj.1,hj.2⟩,Q,by omega,?_,?_⟩
  · intro t ht
    have htS : t ∈ Q.support := by
      obtain ⟨i,_,_,he⟩ := ht
      exact ⟨i,he⟩
    obtain ⟨i,hi,he⟩ := hQS htS
    change P.vertexAt i=t at he
    have hi0 : 0 < i := by
      by_contra hn
      have hz : i=0 := by omega
      rw [hz,P.vertexAt_zero] at he
      exact Q.interior_ne_left ht he.symm
    have hij : i < j := by
      by_contra hn
      have hz : i=j := by omega
      rw [hz] at he
      exact Q.interior_ne_right ht he.symm
    exact ⟨he ▸ hC i hi0 (hi.trans hj.1),he ▸ hmin i hij⟩
  · intro t ht
    obtain ⟨i,hi,he⟩ := hQS ht
    change P.vertexAt i=t at he
    by_cases hz : i=0
    · rw [hz,P.vertexAt_zero] at he
      exact Or.inl he.symm
    · exact Or.inr (he ▸ hC i (by omega) (hi.trans hj.1))

omit [Fintype V] in
/-- A connected region with an initial contact and a target contains
a path starting at that contact vertex, stopping at its first target. -/
theorem exists_first_target_path {a : V} {C T : Set V}
    (hc : CutConnected G C) (_ha : a ∉ C) (haT : a ∉ T)
    (hcontact : HasContact G a C) (ht : (C∩T).Nonempty) :
    ∃ t ∈ C∩T, ∃ P : InducedPath G a t,
      1 ≤ P.length ∧ P.interior ⊆ C\T ∧ P.support ⊆ insert a C := by
  obtain ⟨t,htC,htT⟩ := ht
  obtain ⟨P,hP⟩ := exists_inducedPath_in_cutConnected
    (hc.insert_contact hcontact) (show a ∈ insert a C from Or.inl rfl)
    (show t ∈ insert a C from Or.inr htC)
  apply P.first_target_prefix haT htT
  intro i hi hil
  exact (hP (P.vertexAt_mem_support i)).resolve_left (P.vertexAt_ne_start hi hil)

/-- Prepend a vertex seeing only the first vertex of the path.
Record that the new interior is contained in the old interior
plus the old initial vertex, and that the support gains no other
vertices. -/
theorem InducedPath.prepend_with_regions {a x y : V} {C : Set V}
    (P : InducedPath G x y) (_hp : 1 ≤ P.length)
    (hout : a ∉ P.support) (hax : G.Adj a x)
    (hmiss : ∀ t ∈ P.support, t≠x → ¬ G.Adj a t)
    (hI : P.interior ⊆ C) :
    ∃ Q : InducedPath G a y, Q.length=P.length+1 ∧
      Q.interior ⊆ insert x C ∧ Q.support ⊆ insert a P.support := by
  obtain ⟨Q,hQL,hidx⟩ := P.prepend_external hout hax
    (fun i hi hil => hmiss _ (P.vertexAt_mem_support i) (P.vertexAt_ne_start hi hil))
  refine ⟨Q,hQL,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,hil,he⟩ := Q.exists_interior_offset ht
    have h := (hidx i hi (by omega)).symm.trans he
    by_cases h1 : i=1
    · rw [h1,Nat.sub_self,P.vertexAt_zero] at h
      exact Or.inl h.symm
    · exact Or.inr (h ▸ hI (P.vertexAt_interior (by omega) (by omega)))
  · intro t ht
    obtain ⟨i,hi,he⟩ := Q.mem_support_iff_index.mp ht
    by_cases h0 : i=0
    · rw [h0,Q.vertexAt_zero] at he
      exact Or.inl he.symm
    · have h := (hidx i (by omega) hi).symm.trans he
      exact Or.inr (h ▸ P.vertexAt_mem_support (i-1))

/-- Prepend from outside the interior region, using the terminal and
region noncontacts directly. -/
theorem InducedPath.prepend_through_region {a x y : V} {C : Set V}
    (P : InducedPath G x y) (hp : 1 ≤ P.length)
    (hax : G.Adj a x) (hay : a ≠ y) (haC : a ∉ C)
    (hmissY : ¬ G.Adj a y) (hmissC : ∀ t ∈ C, ¬ G.Adj a t)
    (hI : P.interior ⊆ C) :
    ∃ Q : InducedPath G a y, Q.length=P.length+1 ∧
      Q.interior ⊆ insert x C ∧ Q.support ⊆ insert a P.support := by
  apply P.prepend_with_regions hp ?_ hax ?_ hI
  · intro h
    rcases P.support_endpoint_or_interior h with he|he|he
    · exact hax.ne he
    · exact hay he
    · exact haC (hI he)
  · intro t ht hne
    rcases P.support_endpoint_or_interior ht with he|he|he
    · exact False.elim (hne he)
    · exact he.symm ▸ hmissY
    · exact hmissC t (hI he)

end EvenHoleFreeGraphs
