module

public import EvenHoleFreeGraphs.Core.Induced
public import EvenHoleFreeGraphs.Core.LocalObstructions

/-! Closed-neighbourhood domination and transfer of two-clique covers, including induced restrictions. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Closed neighbourhood, distinct from the open neighbourhood in
the definition of bisimpliciality. -/
def closedNeighborhood (G : SimpleGraph V) (a : V) : Set V :=
  insert a (G.neighborSet a)

/-- The closed neighbourhood has one more vertex than the open one. -/
theorem closedNeighborhood_ncard (a : V) :
    (closedNeighborhood G a).ncard = (G.neighborSet a).ncard + 1 := by
  exact Set.ncard_insert_of_notMem G.notMem_neighborSet_self

omit [Fintype V] in
/-- Inclusion of closed neighbourhoods implies inclusion of supports in
any class excluding the larger neighbourhood's centre. -/
theorem support_subset_of_closed_subset {K : Set V} {a v : V}
    (ha : a ∉ K) (h : closedNeighborhood G v ⊆ closedNeighborhood G a) :
    supportIn G K v ⊆ supportIn G K a := by
  intro z hz
  have hz' : z ∈ closedNeighborhood G a := h (Or.inr hz.1)
  rcases hz' with he | he
  · exact False.elim (ha (he ▸ hz.2))
  · exact ⟨he, hz.2⟩


omit [Fintype V] in
/-- Membership in the antineighbourhood of a single vertex `m` is non-membership
in its closed neighbourhood. -/
theorem mem_antineighborhood_singleton_iff {v m : V} :
    v ∈ antineighborhood G ({m} : Set V) ↔ v ∉ closedNeighborhood G m := by
  constructor
  · intro hv
    rintro (he | ha)
    · exact hv.1 he
    · exact hv.2 m rfl ha.symm
  · intro hv
    refine ⟨fun he => hv (Or.inl he), ?_⟩
    intro t ht ha
    have he : t = m := ht
    exact hv (Or.inr (he ▸ ha.symm))

omit [Fintype V] in
/-- A cover of the neighbours other than m can be completed by m
when m is adjacent to w and to all those other neighbours. -/
theorem bisimplicial_of_dominating_cliques {w m : V} {C D : Set V}
    (hwm : G.Adj w m)
    (hcomplete : ∀ t ∈ G.neighborSet w, t ≠ m → G.Adj m t)
    (hC : G.IsClique C) (hD : G.IsClique D)
    (hcover : G.neighborSet w \ ({m} : Set V) ⊆ C ∪ D) :
    Bisimplicial G w := by
  let E := G.neighborSet w \ ({m} : Set V)
  refine ⟨insert m (C ∩ E), D ∩ E, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact False.elim (hne (hx.trans hy.symm))
    · exact hx.symm ▸ hcomplete y hy.2.1 hy.2.2
    · exact hy.symm ▸ (hcomplete x hx.2.1 hx.2.2).symm
    · exact hC hx.1 hy.1 hne
  · intro x hx y hy hne
    exact hD hx.1 hy.1 hne
  · ext t
    constructor
    · intro ht
      by_cases he : t = m
      · exact Or.inl (Or.inl he)
      · have htE : t ∈ E := ⟨ht,he⟩
        rcases hcover htE with hc | hd
        · exact Or.inl (Or.inr ⟨hc,htE⟩)
        · exact Or.inr ⟨hd,htE⟩
    · rintro ((he | ht) | ht)
      · exact he.symm ▸ hwm
      · exact ht.2.1
      · exact ht.2.1

omit [Fintype V] in
/-- Distinct vertices with contained closed neighbourhoods are adjacent,
and the larger centre sees every other neighbour of the smaller. -/
theorem closed_subset_incidence {w m : V} (hne : w ≠ m)
    (hsub : closedNeighborhood G w ⊆ closedNeighborhood G m) :
    G.Adj w m ∧ ∀ t ∈ G.neighborSet w, t ≠ m → G.Adj m t := by
  have hw : w ∈ closedNeighborhood G m := hsub (Or.inl rfl)
  refine ⟨?_,?_⟩
  · rcases hw with he | ha
    · exact False.elim (hne he)
    · exact ha.symm
  · intro t ht htm
    rcases hsub (show t ∈ closedNeighborhood G w from Or.inr ht) with he | ha
    · exact False.elim (htm he)
    · exact ha

omit [Fintype V] in
/-- Bisimpliciality descends from `m` to `w` when the closed neighbourhood of `w`
lies in that of `m`.

Manuscript statement: `obs:domination`.
-/
theorem bisimplicial_of_closed_subset {w m : V}
    (hne : w ≠ m) (hsub : closedNeighborhood G w ⊆ closedNeighborhood G m)
    (hb : Bisimplicial G m) : Bisimplicial G w := by
  obtain ⟨hwm,hcomplete⟩ := closed_subset_incidence hne hsub
  obtain ⟨C,D,hC,hD,he⟩ := hb
  apply bisimplicial_of_dominating_cliques hwm hcomplete hC hD
  intro t ht
  rw [← he]
  exact hcomplete t ht.1 ht.2

omit [Fintype V] in
/-- Closed-neighbourhood inclusion survives induced restrictions
when both centres are retained.

Manuscript statement: `obs:domination`.
-/
theorem closed_subset_induce {S : Set V} [Fintype S] {w m : S}
    (hsub : closedNeighborhood G (w : V) ⊆ closedNeighborhood G (m : V)) :
    closedNeighborhood (G.induce S) w ⊆ closedNeighborhood (G.induce S) m := by
  intro t ht
  have ht' : (t : V) ∈ closedNeighborhood G (w : V) := by
    rcases ht with he | ha
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr ha
  rcases hsub ht' with he | ha
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr ha

omit [Fintype V] in
/-- The dominated vertex may itself have been deleted. If all of its
neighbours other than the dominating centre survive, bisimpliciality of that
centre in the restriction suffices for bisimpliciality of the deleted vertex. -/
theorem bisimplicial_of_dominated_restriction {S : Set V} [Fintype S]
    {w : V} {m : S} (hne : w ≠ (m : V))
    (hsub : closedNeighborhood G w ⊆ closedNeighborhood G (m : V))
    (hfull : G.neighborSet w \ ({(m : V)} : Set V) ⊆ S)
    (hb : Bisimplicial (G.induce S) m) : Bisimplicial G w := by
  obtain ⟨hwm,hcomplete⟩ := closed_subset_incidence hne hsub
  obtain ⟨C,D,hC,hD,he⟩ := hb
  have himage (T : Set S) (hT : (G.induce S).IsClique T) :
      G.IsClique (Subtype.val '' T) := by
    rintro x ⟨x',hx',rfl⟩ y ⟨y',hy',rfl⟩ hne'
    exact hT hx' hy' (fun he => hne' (congrArg Subtype.val he))
  apply bisimplicial_of_dominating_cliques hwm hcomplete
    (himage C hC) (himage D hD)
  intro t ht
  let t' : S := ⟨t,hfull ht⟩
  have ht' : t' ∈ (G.induce S).neighborSet m := hcomplete t ht.1 ht.2
  rw [he] at ht'
  rcases ht' with hc | hd
  · exact Or.inl ⟨t',hc,rfl⟩
  · exact Or.inr ⟨t',hd,rfl⟩

omit [Fintype V] in
/-- An induced claw at a vertex obstructs its two-clique cover. -/
theorem not_bisimplicial_of_claw {m b c d : V} (hcl : ClawAt G m b c d) :
    ¬ Bisimplicial G m := by
  rintro ⟨C,D,hC,hD,he⟩
  obtain ⟨hbc,hbd,hcd,hmb,hmc,hmd,hnbc,hnbd,hncd⟩ := hcl
  have hb : b ∈ C ∪ D := by rw [← he]; exact hmb
  have hc : c ∈ C ∪ D := by rw [← he]; exact hmc
  have hd : d ∈ C ∪ D := by rw [← he]; exact hmd
  rcases hb with hb | hb <;> rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    first
    | exact hnbc (hC hb hc hbc)
    | exact hnbd (hC hb hd hbd)
    | exact hncd (hC hc hd hcd)
    | exact hnbc (hD hb hc hbc)
    | exact hnbd (hD hb hd hbd)
    | exact hncd (hD hc hd hcd)

end EvenHoleFreeGraphs
