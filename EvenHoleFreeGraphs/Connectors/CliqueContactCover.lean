module

public import EvenHoleFreeGraphs.Core.CardinalityExtrema
public import EvenHoleFreeGraphs.Core.LocalObstructions
public import EvenHoleFreeGraphs.Core.Connectivity
public import EvenHoleFreeGraphs.Core.SixHole
public import EvenHoleFreeGraphs.Core.Theta

/-! Covering a clique by one of its vertices. If the supports of a family on a
clique form a chain, some clique vertex is adjacent to every member of the
family. Used in the edge-protection finish. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- If every member of `F` contacts the nonempty set `K` and the supports
`N(f) ∩ K` form a chain, some `k ∈ K` is adjacent to all of `F`.
This is the minimum-member argument for a finite chain of nonempty sets.

Manuscript proof: `lem:clique-cover`.
-/
theorem chain_contact_cover {F K : Set V}
    (hKn : K.Nonempty)
    (hcontact : ∀ f∈F, HasContact G f K)
    (hchain : ∀ f∈F, ∀ g∈F,
      supportIn G K f⊆supportIn G K g ∨ supportIn G K g⊆supportIn G K f) :
    ∃ k∈K, ∀ f∈F, G.Adj f k := by
  classical
  by_cases hn : F.toFinset.Nonempty
  · obtain ⟨f,hf,hmin⟩ := exists_ncard_min_member hn (supportIn G K)
    have hfF : f∈F := Set.mem_toFinset.mp hf
    obtain ⟨k,hk,hfk⟩ := hcontact f hfF
    refine ⟨k,hk,?_⟩
    intro g hg
    have hsub : supportIn G K f⊆supportIn G K g := by
      rcases hchain f hfF g hg with h|h
      · exact h
      · have he := Set.eq_of_subset_of_ncard_le h
          (hmin g (Set.mem_toFinset.mpr hg))
        rw [he]
    exact (hsub ⟨hfk,hk⟩).1
  · obtain ⟨k,hk⟩ := hKn
    exact ⟨k,hk,fun f hf => False.elim (hn ⟨f,Set.mem_toFinset.mpr hf⟩)⟩

/-- Clique contact cover. Disjoint anticomplete cliques K and C
and a family F outside them, with clique supports of C in F.
Every member of F contacts both K and C. Square and six-hole exclusion
make the nonempty contact sets on K nested; the chain covering lemma
then gives one vertex of K adjacent to all of F.

Manuscript statement: `lem:clique-cover`.
-/
theorem clique_contact_cover_of_clique {C K F : Set V}
    (hG : SquareFree G) (h6 : ∀ H : Set V, ¬ IsHoleOfLength G 6 H)
    (hKC : Disjoint K C) (hFK : Disjoint F K) (hFC : Disjoint F C)
    (hanti : Anticomplete G K C) (hK : G.IsClique K) (hKn : K.Nonempty)
    (hC : G.IsClique C) (hcl : ∀ c∈C, G.IsClique (supportIn G F c))
    (hcontact : ∀ f∈F, HasContact G f K)
    (hcontactC : ∀ f∈F, HasContact G f C) :
    ∃ k∈K, ∀ f∈F, G.Adj f k := by
  classical
  apply chain_contact_cover hKn hcontact
  intro f hf g hg
  by_contra hn
  obtain ⟨k,hk,hkg⟩ := Set.not_subset.mp (fun h => hn (Or.inl h))
  obtain ⟨l,hl,hlf⟩ := Set.not_subset.mp (fun h => hn (Or.inr h))
  have hkg' : ¬ G.Adj g k := fun h => hkg ⟨h,hk.2⟩
  have hlf' : ¬ G.Adj f l := fun h => hlf ⟨h,hl.2⟩
  have hkl : k≠l := fun h => hkg' (h.symm ▸ hl.1)
  have hfg : f≠g := fun h => hkg' (h ▸ hk.1)
  have hfg' : ¬ G.Adj f g := by
    intro h
    exact hG f k l g
      (fun h => Set.disjoint_left.mp hFK hf (h.symm ▸ hl.2))
      (fun h => Set.disjoint_left.mp hFK hg (h ▸ hk.2))
      hk.1 (hK hk.2 hl.2 hkl) hl.1.symm h.symm hlf' (fun h => hkg' h.symm)
  obtain ⟨c,hc,hfc⟩ := hcontactC f hf
  obtain ⟨d,hd,hgd⟩ := hcontactC g hg
  have hcf := hfc.symm
  have hdg := hgd.symm
  have hcK (k : V) (hk : k∈K) : ¬ G.Adj c k :=
    fun h => hanti k hk c hc h.symm
  have hdK (k : V) (hk : k∈K) : ¬ G.Adj d k :=
    fun h => hanti k hk d hd h.symm
  have hgc : ¬ G.Adj g c := fun h => hfg'
    (hcl c hc ⟨hcf,hf⟩ ⟨h.symm,hg⟩ hfg)
  have hfd : ¬ G.Adj f d := fun h => hfg'
    (hcl d hd ⟨h.symm,hf⟩ ⟨hdg,hg⟩ hfg)
  have hcd : c≠d := fun h => hgc (h.symm ▸ hdg.symm)
  have hneFC (v : V) (hv : v ∈ F) (z : V) (hz : z ∈ C) : v≠z :=
    fun h => Set.disjoint_left.mp hFC hv (h.symm ▸ hz)
  have hneFK (v : V) (hv : v ∈ F) (z : V) (hz : z ∈ K) : v≠z :=
    fun h => Set.disjoint_left.mp hFK hv (h.symm ▸ hz)
  have hCK (z : V) (hz : z ∈ C) (v : V) (hv : v ∈ K) : z≠v :=
    fun h => Set.disjoint_left.mp hKC hv (h ▸ hz)
  exact two_coordinate_six_hole_impossible h6 hfg hcd hkl
    hcf.symm hdg.symm hk.1 hl.1 (hC hc hd hcd) (hK hk.2 hl.2 hkl)
    hfg' hfd hgc hlf' hkg' (hcK k hk.2) (hcK l hl.2) (hdK k hk.2) (hdK l hl.2)
    ⟨hneFC f hf c hc,hneFC f hf d hd,hneFK f hf k hk.2,hneFK f hf l hl.2,
      hneFC g hg c hc,hneFC g hg d hd,hneFK g hg k hk.2,hneFK g hg l hl.2,
      hCK c hc k hk.2,hCK c hc l hl.2,hCK d hd k hk.2,hCK d hd l hl.2⟩

end EvenHoleFreeGraphs
