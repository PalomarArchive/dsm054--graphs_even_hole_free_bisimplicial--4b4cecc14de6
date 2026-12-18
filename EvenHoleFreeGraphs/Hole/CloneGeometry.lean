module

public import EvenHoleFreeGraphs.Hole.AttachmentIntervals
public import EvenHoleFreeGraphs.Core.ArcClosure

/-! A nonedge between B and a clone forces the B-endpoint to be a
pyramid with apex at the clone base. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Normalize the clone base to zero; its other two contacts are
the predecessor and successor in the cyclic enumeration. -/
theorem clone_indexing {H : Set V} {c a : V}
    (hH : IsHole G H) (hc : CloneAt G H c a) :
    ∃ n : ℕ, ∃ hn : 4 ≤ n, ∃ f : Fin n ↪ V,
      Set.range f = H ∧
      (∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j) ∧
      f ⟨0,by omega⟩ = a ∧
      ∀ i : Fin n, G.Adj c (f i) ↔ i.val = 0 ∨ i.val = 1 ∨ i.val+1 = n := by
  obtain ⟨n,hn,f,hf,ha⟩ := hH
  obtain ⟨hcH,haH,x,hxH,z,hzH,hxz,hxa,haz,_,hcl⟩ := hc
  rw [← hf] at haH
  obtain ⟨s,hs⟩ := haH
  let g := rotateEmbedding f s
  have hg := (rotateEmbedding_range f s).trans hf
  have hga : ∀ i j, G.Adj (g i) (g j) ↔ (SimpleGraph.cycleGraph n).Adj i j :=
    fun i j => (ha _ _).trans (rotateIndex_adj hn s i j)
  let o : Fin n := ⟨0,by omega⟩
  have hzero : g o = a := by
    change f (rotateIndex s o) = a
    rw [show o = (⟨0,by omega⟩ : Fin n) from rfl,rotateIndex_zero]
    exact hs
  rw [← hg] at hxH hzH
  obtain ⟨i,hi⟩ := hxH
  obtain ⟨j,hj⟩ := hzH
  have hne : i.val ≠ j.val := by
    intro h
    have he : i=j := Fin.ext h
    exact hxz (hi.symm.trans ((congrArg g he).trans hj))
  have hio : G.Adj (g o) (g i) := by rw [hzero,hi]; exact hxa.symm
  have hjo : G.Adj (g o) (g j) := by rw [hzero,hj]; exact haz
  have hidx (t : Fin n) (h : G.Adj (g o) (g t)) :
      t.val=1 ∨ t.val+1=n := by
    have ht := (cycle_adj_indices hn o t).1 ((hga o t).1 h)
    change 0+1=t.val ∨ t.val+1=0 ∨ (0=0 ∧ t.val+1=n) ∨
      (t.val=0 ∧ 0+1=n) at ht
    omega
  have hip := hidx i hio
  have hjp := hidx j hjo
  refine ⟨n,hn,g,hg,hga,hzero,?_⟩
  intro t
  have htH : g t ∈ H := by rw [← hg]; exact ⟨t,rfl⟩
  rw [hcl _ htH]
  constructor
  · rintro (h | h | h)
    · have h' := congrArg Fin.val (g.injective (h.trans hi.symm))
      omega
    · have h' := congrArg Fin.val (g.injective (h.trans hzero.symm))
      change t.val=0 at h'
      omega
    · have h' := congrArg Fin.val (g.injective (h.trans hj.symm))
      omega
  · intro ht
    have hcases : t.val=i.val ∨ t.val=0 ∨ t.val=j.val := by omega
    rcases hcases with h | h | h
    · exact Or.inl ((congrArg g (Fin.ext h)).trans hi)
    · exact Or.inr (Or.inl ((congrArg g (show t=o from Fin.ext h)).trans hzero))
    · exact Or.inr (Or.inr ((congrArg g (Fin.ext h)).trans hj))

omit [Fintype V] in
/-- Replacing the base of a clone by the clone gives another hole. -/
theorem clone_replacement_hole {H : Set V} {c a : V}
    (hH : IsHole G H) (hc : CloneAt G H c a) :
    IsHole G (insert c (H \ {a})) := by
  obtain ⟨n,hn,f,hf,ha,hs,hcl⟩ := clone_indexing hH hc
  have hout : c ∉ Set.range f := by rw [hf]; exact hc.1
  have hcontact (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ n-1) :
      G.Adj c (arcVertex (by omega : 0<n) f i) ↔ i=1 ∨ i=n-1 := by
    rw [show arcVertex (by omega : 0<n) f i = f ⟨i,by omega⟩ from
      arcVertex_fin _ f ⟨i,by omega⟩,hcl]
    change (i=0 ∨ i=1 ∨ i+1=n) ↔ i=1 ∨ i=n-1
    omega
  have hh := closed_arc_hole_exact hn f ha hout
    (l := 1) (r := n-1) (by omega) (by omega) (by omega) hcontact
  have he : holeArc (by omega : 0<n) f 1 (n-1) = H \ {a} := by
    ext z
    constructor
    · rintro ⟨i,hi,hir,hez⟩
      have hi' : i<n := by omega
      rw [show arcVertex (by omega : 0<n) f i = f ⟨i,hi'⟩ from
        arcVertex_fin _ f ⟨i,hi'⟩] at hez
      refine ⟨hf ▸ ⟨⟨i,hi'⟩,hez⟩,?_⟩
      intro hz
      have hzero := congrArg Fin.val (f.injective (hez.trans (hz.trans hs.symm)))
      change i=0 at hzero
      omega
    · rintro ⟨hz,hza⟩
      rw [← hf] at hz
      obtain ⟨i,hi⟩ := hz
      have hne : i.val≠0 := by
        intro h
        exact hza (hi.symm.trans ((congrArg f (Fin.ext h)).trans hs))
      refine ⟨i.val,by omega,by have := i.isLt; omega,?_⟩
      exact (arcVertex_fin _ f i).trans hi
  rw [he] at hh
  exact ⟨_,hh⟩

/-- If b misses the clone but sees its base, clone replacement
deletes exactly one contact of b. Odd contact parity forces exactly
two surviving contacts, which must form an edge. The B-contact
condition rules out either of those contacts being adjacent to the base. -/
theorem clone_nonedge_contact_pair {H : Set V} {b c a : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hbH : b ∉ H) (h3 : 3 ≤ (supportIn G H b).ncard)
    (hc : CloneAt G H c a)
    (hne : b ≠ c) (hn : ¬ G.Adj b c) (hba : G.Adj b a) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ a ∧ y ≠ a ∧ G.Adj x y ∧
      ∀ t ∈ H, G.Adj b t ↔ t = x ∨ t = y ∨ t = a := by
  classical
  let H' := insert c (H \ {a})
  let S := supportIn G H b
  let T := supportIn G H' b
  have hbH' : b ∉ H' := by
    rintro (h | h)
    · exact hne h
    · exact hbH h.1
  have hH' : IsHole G H' := clone_replacement_hole hH hc
  have haS : a ∈ S := ⟨hba,hc.2.1⟩
  have he : T = S \ {a} := by
    ext t
    constructor
    · rintro ⟨hadj,ht⟩
      rcases ht with h | h
      · exact False.elim (hn (h ▸ hadj))
      · exact ⟨⟨hadj,h.1⟩,h.2⟩
    · rintro ⟨ht,hna⟩
      exact ⟨ht.1,Or.inr ⟨ht.2,hna⟩⟩
  have hcard : T.ncard+1=S.ncard := by rw [he,Set.ncard_sdiff_singleton_add_one haS]
  change 3 ≤ S.ncard at h3
  have hodd : S.ncard%2=1 := contact_card_odd hG hH hbH h3
  have htwo : T.ncard=2 := by
    by_contra h
    have hge : 3 ≤ T.ncard := by omega
    have hodd' : T.ncard%2=1 := contact_card_odd hG hH' hbH' hge
    omega
  obtain ⟨x,y,hxy,ht⟩ := Set.ncard_eq_two.mp htwo
  have hx : x ∈ T := by rw [ht]; simp
  have hy : y ∈ T := by rw [ht]; simp
  have hx' : x ∈ S \ {a} := he ▸ hx
  have hy' : y ∈ S \ {a} := he ▸ hy
  have hcont' (t : V) (ht' : t ∈ H') : G.Adj b t ↔ t=x ∨ t=y := by
    have h : G.Adj b t ↔ t ∈ T := ⟨fun h => ⟨h,ht'⟩,fun h => h.1⟩
    rw [ht] at h
    exact h
  have hxyadj := two_contacts_adjacent hG hH' hbH' hx.2 hy.2 hxy hcont'
  have hcont (t : V) (ht' : t ∈ H) : G.Adj b t ↔ t=x ∨ t=y ∨ t=a := by
    constructor
    · intro h
      by_cases hta : t=a
      · exact Or.inr (Or.inr hta)
      · have hT : t ∈ T := he.symm ▸ (show t ∈ S \ {a} from ⟨⟨h,ht'⟩,hta⟩)
        rw [ht] at hT
        rcases hT with hT | hT
        · exact Or.inl hT
        · exact Or.inr (Or.inl hT)
    · rintro (rfl | rfl | rfl)
      · exact hx.1
      · exact hy.1
      · exact hba
  exact ⟨x,hx'.1.2,y,hy'.1.2,hx'.2,hy'.2,hxyadj,hcont⟩

end EvenHoleFreeGraphs
