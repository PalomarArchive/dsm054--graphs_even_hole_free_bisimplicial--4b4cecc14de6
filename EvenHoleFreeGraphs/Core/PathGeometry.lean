module

public import EvenHoleFreeGraphs.Core.InducedPath
public import EvenHoleFreeGraphs.Core.Connectivity
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A shortest walk has no chords, so it is an induced path. This gives induced
paths between vertices of a connected set, with their interior vertices. Used by
the indexed-path lemmas in `Core/PathIndex`. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- A shortest walk has no chord: replacing the section between two
nonconsecutive adjacent vertices by a single edge would shorten it. -/
theorem shortest_walk_adj_iff {x y : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  constructor
  · intro hadj
    have hmin (s t : ℕ) (ht : t ≤ p.length)
        (hedge : G.Adj (p.getVert s) (p.getVert t)) : t ≤ s + 1 := by
      let q := ((p.take s).concat hedge).append (p.drop t)
      have hle := G.dist_le q
      have hlen : q.length = min s p.length + 1 + (p.length - t) := by
        simp [q, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      rw [← hp, hlen] at hle
      have hm := min_le_left s p.length
      omega
    have h₁ := hmin i j hj hadj
    have h₂ := hmin j i hi hadj.symm
    have hne : i ≠ j := by
      intro he
      exact hadj.ne (congrArg p.getVert he)
    omega
  · rintro (he | he)
    · rw [← he]
      exact p.adj_getVert_succ (by omega)
    · rw [← he]
      exact (p.adj_getVert_succ (by omega)).symm

/-- Reachable vertices are joined by an induced path: a shortest walk
has no chords, so its vertex sequence is an `InducedPath`. -/
theorem exists_inducedPath_of_reachable {x y : V}
    (hr : G.Reachable x y) : Nonempty (InducedPath G x y) := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hpath := p.isPath_of_length_eq_dist hp
  refine ⟨{
    length := p.length
    vertices := ⟨fun i => p.getVert i.val, ?_⟩
    first := p.getVert_zero
    last := p.getVert_length
    adj_iff := ?_
  }⟩
  · intro i j he
    apply Fin.ext
    exact hpath.getVert_injOn (by omega : i.val ≤ p.length)
      (by omega : j.val ≤ p.length) he
  · intro i j
    exact shortest_walk_adj_iff p hp (by omega : i.val ≤ p.length)
      (by omega : j.val ≤ p.length)

/-- Internal vertices of a path, excluding its two ends by index.
This representation is convenient for concatenating paths. -/
def InducedPath.interior {x y : V} (p : InducedPath G x y) : Set V :=
  {z | ∃ i : Fin (p.length + 1), 0 < i.val ∧ i.val < p.length ∧ p.vertices i = z}

/-- Interior vertices differ from the start vertex. -/
theorem InducedPath.interior_ne_left {x y z : V} (p : InducedPath G x y)
    (hz : z ∈ p.interior) : z ≠ x := by
  obtain ⟨i, hi, _, he⟩ := hz
  intro h
  have hidx := p.vertices.injective (he.trans (h.trans p.first.symm))
  have hval : i.val = 0 := congrArg Fin.val hidx
  omega

/-- Interior vertices differ from the end vertex. -/
theorem InducedPath.interior_ne_right {x y z : V} (p : InducedPath G x y)
    (hz : z ∈ p.interior) : z ≠ y := by
  obtain ⟨i, _, hi, he⟩ := hz
  intro h
  have hidx := p.vertices.injective (he.trans (h.trans p.last.symm))
  have hval : i.val = p.length := congrArg Fin.val hidx
  omega

/-- Distinct nonadjacent ends force a path of length at least two. -/
theorem InducedPath.two_le_length {x y : V} (p : InducedPath G x y)
    (hne : x ≠ y) (hn : ¬ G.Adj x y) : 2 ≤ p.length := by
  by_contra h
  have hcases : p.length = 0 ∨ p.length = 1 := by omega
  rcases hcases with h0 | h1
  · have he : (0 : Fin (p.length + 1)) = Fin.last p.length := by
      apply Fin.ext
      exact h0.symm
    exact hne (p.first.symm.trans ((congrArg p.vertices he).trans p.last))
  · apply hn
    have h := (p.adj_iff 0 (Fin.last p.length)).2 (Or.inl h1.symm)
    rwa [p.first, p.last] at h

/-- A cut-connected set contains an induced path between any two of
its vertices. The endpoints are allowed to coincide. -/
theorem exists_inducedPath_in_cutConnected {C : Set V} {x y : V}
    (hc : CutConnected G C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ p : InducedPath G x y, p.support ⊆ C := by
  classical
  let L := G.induce C
  let x' : C := ⟨x,hx⟩
  let y' : C := ⟨y,hy⟩
  let R : Set V := {v | ∃ hv : v ∈ C, L.Reachable x' ⟨v,hv⟩}
  have hhit : (C ∩ R).Nonempty := ⟨x,hx,hx,SimpleGraph.Reachable.refl x'⟩
  have hclosed : ∀ v ∈ C ∩ R, ∀ w ∈ C, G.Adj v w → w ∈ R := by
    intro v hv w hw hvw
    obtain ⟨hvC,hvr⟩ := hv.2
    exact ⟨hw,hvr.trans (show L.Adj ⟨v,hvC⟩ ⟨w,hw⟩ from hvw).reachable⟩
  obtain ⟨hyC,hyr⟩ := hc R hhit hclosed hy
  have hyr' : L.Reachable x' y' := hyr
  obtain ⟨p⟩ := exists_inducedPath_of_reachable hyr'
  let q : InducedPath G x y := {
    length := p.length
    vertices := p.vertices.trans ⟨Subtype.val,Subtype.val_injective⟩
    first := congrArg Subtype.val p.first
    last := congrArg Subtype.val p.last
    adj_iff := p.adj_iff
  }
  refine ⟨q,?_⟩
  rintro v ⟨i,hi⟩
  change (p.vertices i).val = v at hi
  rw [← hi]
  exact (p.vertices i).property

/-- Two external vertices contacting a cut-connected set can be linked
by an induced path whose internal vertices are all in that set. Use
reachability in the induced graph on the set and the two endpoints,
then choose a shortest path in that graph. -/
theorem exists_inducedPath_through {T : Set V} {x y : V}
    (hc : CutConnected G T) (hx : HasContact G x T)
    (hy : HasContact G y T) :
    ∃ p : InducedPath G x y, p.interior ⊆ T := by
  have hc' := (hc.insert_contact hy).insert_contact
    (show HasContact G x (insert y T) from by
      obtain ⟨s,hs,hxs⟩ := hx
      exact ⟨s,Or.inr hs,hxs⟩)
  obtain ⟨p,hp⟩ := exists_inducedPath_in_cutConnected hc'
    (show x ∈ insert x (insert y T) from Or.inl rfl)
    (show y ∈ insert x (insert y T) from Or.inr (Or.inl rfl))
  refine ⟨p,?_⟩
  intro z hz
  have hs : z ∈ p.support := by
    obtain ⟨i,_,_,hi⟩ := hz
    exact ⟨i,hi⟩
  rcases hp hs with he | he | ht
  · exact False.elim (p.interior_ne_left hz he)
  · exact False.elim (p.interior_ne_right hz he)
  · exact ht

end EvenHoleFreeGraphs
