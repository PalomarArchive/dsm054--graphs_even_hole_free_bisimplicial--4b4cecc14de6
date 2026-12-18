module

public import EvenHoleFreeGraphs.Hole.CommonHatBase

/-! Local connector switching and the clone-clique part of claim (12).
Instead of formalizing shortest paths to a set, start with an induced
connector to one endpoint. If the other endpoint touches it, switch
to that endpoint along an initial interval. A square excludes contact
at the penultimate vertex, so the initial interval avoids the first
endpoint. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Transfer an interior into the antineighbourhood of an enlarged
hole whenever the additional vertex has no contact with the interior. -/
theorem interior_avoids_insert {H : Set V} {x y z : V}
    (p : InducedPath G x y) (hz : z ∈ attachments G H)
    (hp : p.interior ⊆ antineighborhood G H)
    (hn : ∀ t ∈ p.interior, ¬ G.Adj z t) :
    p.interior ⊆ antineighborhood G (insert z H) := by
  intro t ht
  have hm := hp ht
  refine ⟨?_,?_⟩
  · rintro (h | h)
    · obtain ⟨a,ha,hza⟩ := hz.2
      exact hm.2 a ha (h.symm ▸ hza)
    · exact hm.1 h
  · intro a ha hadj
    rcases ha with h | h
    · exact hn t ht (h ▸ hadj.symm)
    · exact hm.2 a h hadj

omit [Fintype V] in
/-- A connector to one of two nonadjacent attachments sharing a
hole-neighbour can avoid the other attachment. The starting vertex
misses that common neighbour. This is the shortest-connector
argument underlying (8) and (12), expressed as prefix switching
in both the manuscript and the formal proof.

Manuscript statement: `lem:avoid-endpoint`.
-/
theorem connector_switch {H : Set V} {x y z h : V}
    (hG : EvenHoleFree G) (hx : x ∉ H)
    (hy : y ∈ attachments G H) (hz : z ∈ attachments G H)
    (hxy : x ≠ y) (_hxz : x ≠ z) (hyz : y ≠ z)
    (hno : ¬ G.Adj y z) (hh : h ∈ H)
    (hyh : G.Adj y h) (hzh : G.Adj z h) (hxh : ¬ G.Adj x h)
    (p : InducedPath G x y) (hp : p.interior ⊆ antineighborhood G H) :
    (∃ q : InducedPath G x y, ¬ G.Adj x z ∧
      q.interior ⊆ antineighborhood G (insert z H)) ∨
    (∃ q : InducedPath G x z, ¬ G.Adj x y ∧
      q.interior ⊆ antineighborhood G (insert y H)) := by
  classical
  have hpos : 1 ≤ p.length := by
    by_contra h'
    have h0 : p.length = 0 := by omega
    exact hxy (p.vertexAt_zero.symm.trans (h0 ▸ p.vertexAt_last))
  by_cases hall : ∀ i ≤ p.length, ¬ G.Adj z (p.vertexAt i)
  · refine Or.inl ⟨p,?_,interior_avoids_insert p hz hp ?_⟩
    · intro hadj
      exact hall 0 (Nat.zero_le _) (p.vertexAt_zero.symm ▸ hadj.symm)
    · intro t ht
      obtain ⟨i,_,hil,he⟩ := ht
      have hval : p.vertexAt i.val = t := by
        simpa [InducedPath.vertexAt,min_eq_left hil.le] using he
      exact fun hadj => hall i.val hil.le (hval.symm ▸ hadj)
  · push Not at hall
    obtain ⟨j,hj,hzj⟩ := hall
    have hjlt : j < p.length := by
      by_contra h'
      have he : j = p.length := by omega
      rw [he,p.vertexAt_last] at hzj
      exact hno hzj.symm
    have hmiss (i : ℕ) (hi : i < p.length) :
        ¬ G.Adj (p.vertexAt i) h := by
      by_cases he : i = 0
      · rwa [he,p.vertexAt_zero]
      · exact (hp (p.vertexAt_interior (by omega) hi)).2 h hh
    have hjgap : j+2 ≤ p.length := by
      by_contra h'
      have he : j+1=p.length := by omega
      have hadj := (p.vertexAt_adj_iff hj (le_refl _)).2 (Or.inl he)
      rw [p.vertexAt_last] at hadj
      have hne : h ≠ p.vertexAt j :=
        fun he => connector_vertex_outside p hx hy.1 hp j hj (he ▸ hh)
      exact squareFree_of_evenHoleFree hG y h z (p.vertexAt j)
        hyz hne hyh hzh.symm hzj hadj hno (fun h' => hmiss j hjlt h'.symm)
    have hbefore (i : ℕ) (hi : i ≤ j) : ¬ G.Adj y (p.vertexAt i) := by
      intro hadj
      have h' : G.Adj (p.vertexAt i) (p.vertexAt p.length) := by
        rw [p.vertexAt_last]
        exact hadj.symm
      have he := (p.vertexAt_adj_iff (by omega : i ≤ p.length) (le_refl _)).1 h'
      omega
    have hxn : ¬ G.Adj x y := by
      intro hadj
      exact hbefore 0 (Nat.zero_le _) (p.vertexAt_zero.symm ▸ hadj.symm)
    refine Or.inr ?_
    by_cases hj0 : j = 0
    · rw [hj0,p.vertexAt_zero] at hzj
      obtain ⟨q⟩ := exists_inducedPath_of_reachable hzj.symm.reachable
      have hlen : q.length = 1 := by
        have h := (q.vertexAt_adj_iff (Nat.zero_le _) (le_refl _)).1
          (by rw [q.vertexAt_zero,q.vertexAt_last]; exact hzj.symm)
        omega
      exact ⟨q,hxn,by
        intro t ht
        obtain ⟨i,hi,hil,_⟩ := ht
        omega⟩
    · let T : Set V := {t | ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ p.vertexAt i = t}
      have hTc : CutConnected G T := by
        apply cutConnected_nat_interval p.vertexAt (by omega : 1 ≤ j)
        intro i hi hil
        exact (p.vertexAt_adj_iff (by omega) (by omega)).2 (Or.inl rfl)
      have hxT : HasContact G x T := by
        refine ⟨p.vertexAt 1,⟨1,le_rfl,by omega,rfl⟩,?_⟩
        have h01 := (p.vertexAt_adj_iff (i := 0) (j := 1)
          (Nat.zero_le _) (by omega)).2 (Or.inl rfl)
        rwa [p.vertexAt_zero] at h01
      have hzT : HasContact G z T :=
        ⟨p.vertexAt j,⟨j,by omega,le_rfl,rfl⟩,hzj⟩
      obtain ⟨q,hq⟩ := exists_inducedPath_through hTc hxT hzT
      refine ⟨q,hxn,interior_avoids_insert q hy ?_ ?_⟩
      · intro t ht
        obtain ⟨i,hi,hil,rfl⟩ := hq ht
        exact hp (p.vertexAt_interior (by omega) (by omega))
      · intro t ht
        obtain ⟨i,hi,hil,rfl⟩ := hq ht
        exact hbefore i hil

end EvenHoleFreeGraphs
