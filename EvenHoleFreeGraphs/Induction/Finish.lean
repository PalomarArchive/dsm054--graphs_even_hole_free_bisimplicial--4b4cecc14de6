module

public import EvenHoleFreeGraphs.Hole.Finish
public import EvenHoleFreeGraphs.Edge.Finish
public import EvenHoleFreeGraphs.Construction.AnchoredRestoration

/-! Completion of the simultaneous induction. Within one step the order is hole,
edge, singleton, empty protector. The induction hypothesis quantifies over all
smaller finite vertex types in the same universe. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The antineighbourhood of the empty protector is the whole vertex set. -/
theorem antineighborhood_empty :
    antineighborhood G (∅ : Set V) = Set.univ := by
  ext v
  simp [antineighborhood]

/-- Singleton protection. If `x` has nonempty antineighbourhood, some vertex of
that antineighbourhood is bisimplicial. This uses the smaller-order hypothesis
and the current-order hole conclusion.

If some neighbour `a` of `x` has nonempty `edgeResidual G x a`, the edge
conclusion for `xa` applies. Otherwise every neighbour of `x` is complete to the
antineighbourhood `M`, so `N(x)` is a clique. The smaller-order hypothesis
applied to `G[M]` with the empty protector gives a bisimplicial vertex, which is
restored to `G`.

Manuscript statement: `lem:singleton-induction`.
-/
theorem singletonConclusion_of_smaller (hG : EvenHoleFree G)
    (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (x : V) (hnd : (antineighborhood G ({x} : Set V)).Nonempty) :
    ∃ v ∈ antineighborhood G ({x} : Set V), Bisimplicial G v := by
  classical
  let M := antineighborhood G ({x} : Set V)
  by_cases h : ∃ a, G.Adj x a ∧ (edgeResidual G x a).Nonempty
  · obtain ⟨a,hxa,ha⟩ := h
    obtain ⟨m,hm,hgood⟩ := edgeConclusion_of_smaller hG hsmall hHole hxa ha
    exact ⟨m,⟨fun he => hm.1 (Or.inl he),
      fun z hz => hm.2 z (Or.inl hz)⟩,hgood⟩
  have hcomplete (a : V) (ha : G.Adj x a) (m : V) (hm : m ∈ M) : G.Adj a m := by
    by_contra hn
    have hmx : m≠x := hm.1
    have hma : m≠a := fun he => hm.2 x rfl (he.symm ▸ ha.symm)
    exact h ⟨a,ha,m,edgeResidual_of_data hmx hma (hm.2 x rfl)
      (fun he => hn he.symm)⟩
  obtain ⟨w,hw⟩ := hnd
  have hN : G.IsClique (G.neighborSet x) := by
    intro a ha b hb hne
    exact common_neighbors_clique_of_squareFree (squareFree_of_evenHoleFree hG)
      (fun he => hw.1 he.symm) (fun had => hw.2 x rfl had.symm)
      ⟨ha,(hcomplete a ha w hw).symm⟩
      ⟨hb,(hcomplete b hb w hw).symm⟩ hne
  let : Fintype M := Fintype.ofFinite M
  have hlt : Fintype.card M < Fintype.card V :=
    card_lt_of_proper_restriction ⟨x,fun hx => hx.1 rfl⟩
  have hMnd : (antineighborhood (G.induce M) (∅ : Set M)).Nonempty := by
    rw [antineighborhood_empty]
    exact ⟨⟨w,hw⟩,Set.mem_univ _⟩
  obtain ⟨v,_,hgood⟩ := (hsmall M (G.induce M) hlt (evenHoleFree_induce hG M)).2
    ∅ (by simp) (by simp) hMnd
  have hremoved (a : V) (ha : a ∈ G.neighborSet (v:V) \ M) : G.Adj x a := by
    by_contra hn
    apply ha.2
    exact ⟨fun he => v.property.2 x rfl (he ▸ ha.1),
      fun z hz had => hn (hz ▸ had).symm⟩
  refine ⟨v,v.property,bisimplicial_of_universal_clique_restoration hgood ?_ ?_⟩
  · intro a ha b hb hne
    exact hN (hremoved a ha) (hremoved b hb) hne
  · intro a ha b hb
    exact hcomplete a (hremoved a ha) b hb.2

/-- The empty protector is immediate from the singleton
assertion unless the graph is complete.

Manuscript statement: `lem:empty-induction`.
-/
theorem emptyConclusion_of_smaller (hG : EvenHoleFree G)
    (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hnd : (antineighborhood G (∅ : Set V)).Nonempty) :
    ∃ v ∈ antineighborhood G (∅ : Set V), Bisimplicial G v := by
  classical
  by_cases h : ∃ x : V, (antineighborhood G ({x} : Set V)).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨v,_,hgood⟩ := singletonConclusion_of_smaller hG hsmall hHole x hx
    exact ⟨v,by rw [antineighborhood_empty]; trivial,hgood⟩
  obtain ⟨v,_⟩ := hnd
  have hcomplete (a b : V) (hne : a≠b) : G.Adj a b := by
    by_contra hn
    exact h ⟨a,b,hne.symm,fun z hz had => hn (hz ▸ had).symm⟩
  exact ⟨v,by rw [antineighborhood_empty]; trivial,
    G.neighborSet v,∅,fun a _ b _ hne => hcomplete a b hne,by simp,by simp⟩

/-- A finite set of size at most two is empty, a singleton,
or an explicit pair of distinct elements. -/
theorem small_protector_cases (Q : Set V) (hcard : Q.ncard ≤ 2) :
    Q=∅ ∨ (∃ x, Q={x}) ∨ (∃ x y, x≠y ∧ Q={x,y}) := by
  classical
  by_cases hn : Q.Nonempty
  · obtain ⟨x,hx⟩ := hn
    by_cases hs : Q ⊆ ({x} : Set V)
    · exact Or.inr (Or.inl ⟨x,Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr hx)⟩)
    obtain ⟨y,hy,hyn⟩ := Set.not_subset.mp hs
    have hxy : x≠y := fun he => hyn he.symm
    have hsub : ({x,y} : Set V) ⊆ Q := by
      intro z hz
      rcases hz with he|he
      · exact he.symm ▸ hx
      · exact he.symm ▸ hy
    have hrev : Q ⊆ ({x,y} : Set V) := by
      by_contra hn
      have hlt := Set.ncard_lt_ncard (show ({x,y} : Set V) ⊂ Q from ⟨hsub,hn⟩)
        (Set.toFinite Q)
      rw [Set.ncard_pair hxy] at hlt
      omega
    exact Or.inr (Or.inr ⟨x,y,hxy,Set.Subset.antisymm hrev hsub⟩)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hn)

/-- Assemble all clique sizes using only the current-order
hole result and strictly smaller simultaneous results.

Manuscript statement: `lem:clique-induction`.
-/
theorem cliqueConclusion_of_smaller (hG : EvenHoleFree G)
    (hsmall : SmallerGraphs V) (hHole : HoleConclusion G) :
    CliqueConclusion G := by
  intro Q hQ hcard hnd
  rcases small_protector_cases Q hcard with he|⟨x,he⟩|⟨x,y,hxy,he⟩
  · subst Q
    exact emptyConclusion_of_smaller hG hsmall hHole hnd
  · subst Q
    exact singletonConclusion_of_smaller hG hsmall hHole x hnd
  · subst Q
    exact edgeConclusion_of_smaller hG hsmall hHole
      (hQ (Or.inl rfl) (Or.inr rfl) hxy) hnd

/-- Manuscript statement: `thm:clique-induction`.
-/
theorem simultaneous_step (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) :
    HoleConclusion G ∧ CliqueConclusion G := by
  have hH := holeConclusion_of_smaller hG hsmall
  exact ⟨hH,cliqueConclusion_of_smaller hG hsmall hH⟩

/-- The two assertions of the 2008 Theorem 1.2, without any
smaller-order hypothesis.

Manuscript statement: `thm:main`.
-/
theorem simultaneous_protection (G : SimpleGraph V) (hG : EvenHoleFree G) :
    HoleConclusion G ∧ CliqueConclusion G := by
  classical
  have aux (n : ℕ) : ∀ (W : Type u) [Fintype W] (J : SimpleGraph W),
      Fintype.card W=n → EvenHoleFree J → HoleConclusion J ∧ CliqueConclusion J := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W inst J hn hJ
      apply simultaneous_step hJ
      intro X instX K hlt hK
      exact ih (Fintype.card X) (by omega) X K rfl hK
  exact aux (Fintype.card V) V G rfl hG

/-- Pointwise form of the protected-hole induction step. -/
theorem hole_protection_of_smaller (G : SimpleGraph V)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (H : Set V) (hH : IsHole G H)
    (hnd : (antineighborhood G H).Nonempty) :
    ∃ v ∈ antineighborhood G H, Bisimplicial G v :=
  holeConclusion_of_smaller hG hsmall H hH hnd

/-- In particular every nonempty EHF graph has a bisimplicial
vertex, the empty-protector specialization of the simultaneous theorem.

Manuscript statement: `cor:reed`.
-/
theorem exists_bisimplicial (G : SimpleGraph V)
    (hG : EvenHoleFree G) (hV : Nonempty V) :
    ∃ v, Bisimplicial G v := by
  obtain ⟨v⟩ := hV
  have hnd : (antineighborhood G (∅ : Set V)).Nonempty := by
    rw [antineighborhood_empty]
    exact ⟨v,Set.mem_univ _⟩
  obtain ⟨w,_,hw⟩ := (simultaneous_protection G hG).2 ∅ (by simp) (by simp) hnd
  exact ⟨w,hw⟩

end EvenHoleFreeGraphs
