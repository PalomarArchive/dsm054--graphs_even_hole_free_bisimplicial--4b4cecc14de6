module

public import EvenHoleFreeGraphs.Core.NeighborhoodMap

/-! Local restoration of a two-clique neighbourhood cover. No
even-hole-free hypothesis or induction conclusion is required. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Each omitted neighbour can be assigned to a clique containing its anchor.
The two covering cliques need not be disjoint.

Manuscript statement: `lem:anchor`.
-/
theorem bisimplicial_of_anchored_cover {v : V} {D A B : Set V}
    (_hD : D ⊆ G.neighborSet v) (hDc : G.IsClique D)
    (hA : G.IsClique A) (hB : G.IsClique B)
    (hcover : G.neighborSet v \ D = A ∪ B)
    (hanchor : ∀ d∈D, ∃ a∈G.neighborSet v \ D,
      G.Adj d a ∧ ∀ t∈G.neighborSet v \ D, G.Adj a t → G.Adj d t) :
    Bisimplicial G v := by
  classical
  let e (x : G.neighborSet v) : V :=
    if hx : (x : V) ∈ D then (hanchor x hx).choose else x
  have hret (x : G.neighborSet v) (hx : (x : V) ∉ D) :
      e x = (x : V) := by simp [e,hx]
  have hdata (x : G.neighborSet v) (hx : (x : V) ∈ D) :
      e x ∈ G.neighborSet v \ D ∧ G.Adj (x : V) (e x) ∧
        ∀ t ∈ G.neighborSet v \ D, G.Adj (e x) t → G.Adj (x : V) t := by
    simpa [e,hx] using (hanchor x hx).choose_spec
  have hcovered (x : G.neighborSet v) : e x ∈ G.neighborSet v \ D := by
    by_cases hx : (x : V) ∈ D
    · exact (hdata x hx).1
    · rw [hret x hx]
      exact ⟨x.property,hx⟩
  apply two_clique_cover_of_assignment hA hB e
  · intro x
    rw [← hcover]
    exact hcovered x
  · intro x y hne h
    by_cases hx : (x : V) ∈ D <;> by_cases hy : (y : V) ∈ D
    · exact hDc hx hy (fun he => hne (Subtype.ext he))
    · have hd := hdata x hx
      rw [hret y hy] at h
      rcases h with he | ha
      · rw [← he]
        exact hd.2.1
      · exact hd.2.2 y ⟨y.property,hy⟩ ha
    · have hd := hdata y hy
      rw [hret x hx] at h
      apply SimpleGraph.Adj.symm
      rcases h with he | ha
      · rw [he]
        exact hd.2.1
      · exact hd.2.2 x ⟨x.property,hx⟩ ha.symm
    · rw [hret x hx,hret y hy] at h
      exact h.elim (fun he => False.elim (hne (Subtype.ext he))) id

/-- Restore omitted neighbours using anchors among the retained
neighbours. This is the induced-restriction form of the local lemma. -/
theorem bisimplicial_of_anchored_restriction [Fintype V] {S : Set V} {v : S}
    (hb : Bisimplicial (G.induce S) v)
    (hD : G.IsClique (G.neighborSet (v : V) \ S))
    (hanchor : ∀ d∈G.neighborSet (v : V) \ S,
      ∃ a∈G.neighborSet (v : V) ∩ S,
        G.Adj d a ∧ ∀ t∈G.neighborSet (v : V) ∩ S,
          G.Adj a t → G.Adj d t) :
    Bisimplicial G (v : V) := by
  classical
  obtain ⟨A,B,hA,hB,hcover⟩ := retained_neighborhood_cover hb
  let D := G.neighborSet (v : V) \ S
  have he : G.neighborSet (v : V) \ D = G.neighborSet (v : V) ∩ S := by
    ext t
    change (G.Adj (v : V) t ∧ ¬ (G.Adj (v : V) t ∧ t∉S)) ↔
      G.Adj (v : V) t ∧ t∈S
    tauto
  apply bisimplicial_of_anchored_cover (D := D) (A := A) (B := B)
    Set.sdiff_subset hD hA hB (he.trans hcover)
  rw [he]
  exact hanchor

/-- A common retained anchor is enough when every omitted neighbour
sees the anchor and all its retained common neighbours with v. -/
theorem bisimplicial_of_single_anchor [Fintype V] {S : Set V} {v : S} {f : V}
    (hb : Bisimplicial (G.induce S) v)
    (hf : f∈G.neighborSet (v : V) ∩ S)
    (hD : G.IsClique (G.neighborSet (v : V) \ S))
    (hsee : ∀ d∈G.neighborSet (v : V) \ S, G.Adj d f)
    (hcomplete : ∀ d∈G.neighborSet (v : V) \ S,
      ∀ t∈G.neighborSet (v : V) ∩ S, G.Adj f t → G.Adj d t) :
    Bisimplicial G (v : V) :=
  bisimplicial_of_anchored_restriction hb hD
    (fun d hd => ⟨f,hf,hsee d hd,hcomplete d hd⟩)

/-- Restoring a clique of neighbours complete to the retained
neighbourhood also works when the retained neighbourhood is empty.

Manuscript statement: `lem:universal-clique-restoration`.
Manuscript proof: `lem:clique-attachment-boundary`.
Manuscript proof: `lem:singleton-induction`.
-/
theorem bisimplicial_of_universal_clique_restoration [Fintype V] {S : Set V} {v : S}
    (hb : Bisimplicial (G.induce S) v)
    (hD : G.IsClique (G.neighborSet (v : V) \ S))
    (hcomplete : ∀ d∈G.neighborSet (v : V) \ S,
      ∀ t∈G.neighborSet (v : V) ∩ S, G.Adj d t) :
    Bisimplicial G (v : V) := by
  classical
  obtain ⟨A,B,hA,hB,hcover⟩ := retained_neighborhood_cover hb
  let D := G.neighborSet (v : V) \ S
  have hret (t : V) (ht : t ∈ A ∪ B) :
      t ∈ G.neighborSet (v : V) ∩ S := by
    rw [hcover]
    exact ht
  refine ⟨A ∪ D,B,?_,hB,?_⟩
  · intro a ha b hbb hne
    rcases ha with ha|ha <;> rcases hbb with hb|hb
    · exact hA ha hb hne
    · exact (hcomplete b hb a (hret a (Or.inl ha))).symm
    · exact hcomplete a ha b (hret b (Or.inl hb))
    · exact hD ha hb hne
  · ext t
    constructor
    · intro ht
      by_cases hs : t ∈ S
      · have h : t ∈ A ∪ B := by
          rw [← hcover]
          exact ⟨ht,hs⟩
        rcases h with ha|hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hb
      · exact Or.inl (Or.inr ⟨ht,hs⟩)
    · rintro ((ha|hd)|hb)
      · exact (hret t (Or.inl ha)).1
      · exact hd.1
      · exact (hret t (Or.inr hb)).1

end EvenHoleFreeGraphs
