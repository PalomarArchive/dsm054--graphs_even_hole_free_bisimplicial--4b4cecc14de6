module

public import EvenHoleFreeGraphs.Construction.CliqueJoin
public import EvenHoleFreeGraphs.Core.InducedPathLift
public import EvenHoleFreeGraphs.Core.NeighborhoodMap
public import EvenHoleFreeGraphs.Induction.CounterexampleReductions

/-! Shortening on a retained union of four classes.
All hypotheses are expressed on original vertices; no argument
about subtype paths or their parity needs to be repeated. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The clique-join graph of `G` restricted to the retained set `U`, with the join classes `T` and `Z` intersected with `U`. -/
def joinRestriction (G : SimpleGraph V) (U T Z : Set V)
    (hd : Disjoint T Z) : SimpleGraph U :=
  cliqueJoinGraph (G.induce U) (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' Z)
    (Set.disjoint_left.mpr (fun _ ht hz => Set.disjoint_left.mp hd ht hz))

/-- If `G` is even-hole-free and the three parity rows hold, the restricted join is even-hole-free. -/
theorem joinRestriction_evenHoleFree {U R S T Z : Set V}
    (hG : EvenHoleFree G)
    (hcover : U ⊆ R ∪ (S ∪ (T ∪ Z)))
    (hR : Disjoint R (S ∪ T ∪ Z))
    (hST : Disjoint S T) (hSZ : Disjoint S Z) (hTZ : Disjoint T Z)
    (hcl : G.IsClique (S ∪ T)) (ha : Anticomplete G T Z)
    (P : CliqueJoinParity G R S T Z) :
    EvenHoleFree (joinRestriction G U T Z hTZ) := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let pre (A : Set V) : Set U := Subtype.val ⁻¹' A
  have hd : CliqueJoinData (G.induce U) (pre R) (pre S) (pre T) (pre Z) := by
    refine ⟨fun u => hcover u.property,?_,?_,?_,?_,?_,?_⟩
    · exact Set.disjoint_left.mpr (fun _ hr h => Set.disjoint_left.mp hR hr h)
    · exact Set.disjoint_left.mpr (fun _ hs ht => Set.disjoint_left.mp hST hs ht)
    · exact Set.disjoint_left.mpr (fun _ hs hz => Set.disjoint_left.mp hSZ hs hz)
    · exact Set.disjoint_left.mpr (fun _ ht hz => Set.disjoint_left.mp hTZ ht hz)
    · exact fun a ha b hb hne => hcl ha hb (fun h => hne (Subtype.ext h))
    · exact fun t ht z hz => ha t ht z hz
  have hp : CliqueJoinParity (G.induce U) (pre R) (pre S) (pre T) (pre Z) := by
    constructor
    · intro t ht z hz Q hQ
      exact P.tzEven t ht z hz Q.liftInduced (Q.liftInduced_subset hQ)
    · intro z hz w hw hne hn Q hQ
      exact P.zzOdd z hz w hw (fun h => hne (Subtype.ext h)) hn
        Q.liftInduced (Q.liftInduced_subset hQ)
    · intro s hs z hz hn Q hQ
      exact P.szOdd s hs z hz hn Q.liftInduced (Q.liftInduced_subset hQ)
  exact cliqueJoin_evenHoleFree (evenHoleFree_induce hG U) hd hp

omit [Fintype V] in
/-- Restoration for a shortened graph: all original neighbours
survive, and the neighbourhood misses at least one side of the
added join. This is independent of how the witness was obtained. -/
theorem bisimplicial_of_joinRestriction {U T Z : Set V}
    {hd : Disjoint T Z} {m : U}
    (hb : Bisimplicial (joinRestriction G U T Z hd) m)
    (hfull : G.neighborSet (m:V) ⊆ U)
    (hmiss : ¬ (HasContact G (m:V) T ∧ HasContact G (m:V) Z)) :
    Bisimplicial G (m:V) := by
  apply bisimplicial_of_retained_embedding (fun z : U => z)
    (fun _ _ h => h) hb hfull (fun _ h => Or.inl h)
  intro a b ha hb' h
  rcases h with h|h|h
  · exact h
  · exact False.elim (hmiss ⟨⟨a,h.1,ha⟩,⟨b,h.2,hb'⟩⟩)
  · exact False.elim (hmiss ⟨⟨b,h.2,hb'⟩,⟨a,h.1,ha⟩⟩)


/-- Safe clique-join reduction. The new protecting edge p-y
excludes the whole interface S ∪ T ∪ Z. A retained residual vertex
missing p and y supplies nonemptiness. Every eligible original
neighbourhood must be retained and must miss one join class.

The latter condition is often obtained by choosing p to cover all
vertices having neighbours in both T and Z. The EHF certificate
and the covering/retention argument are independent.

Manuscript statement: `lem:safe-join`.
-/
theorem exists_bisimplicial_of_safe_join {U R S T Z : Set V}
    {hd : Disjoint T Z} {p y : V}
    (hsmall : SmallerGraphs V)
    (hJ : EvenHoleFree (joinRestriction G U T Z hd))
    (hproper : ∃ w, w ∉ U)
    (hU : U ⊆ R ∪ (S ∪ (T ∪ Z)))
    (hR : Disjoint R (T ∪ Z))
    (hcl : G.IsClique (S ∪ T))
    (hp : p ∈ T) (hy : y ∈ Z) (hpU : p ∈ U) (hyU : y ∈ U)
    (hnd : ∃ q ∈ U ∩ R, ¬ G.Adj q p ∧ ¬ G.Adj q y)
    (hfull : ∀ v ∈ R, ¬ G.Adj v p → ¬ G.Adj v y →
      G.neighborSet v ⊆ U)
    (hsafe : ∀ v ∈ R, ¬ G.Adj v p → ¬ G.Adj v y →
      ¬ (HasContact G v T ∧ HasContact G v Z)) :
    ∃ v ∈ R, ¬ G.Adj v p ∧ ¬ G.Adj v y ∧ Bisimplicial G v := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let J := joinRestriction G U T Z hd
  let p' : U := ⟨p,hpU⟩
  let y' : U := ⟨y,hyU⟩
  have hpy : J.Adj p' y' := Or.inr (Or.inl ⟨hp,hy⟩)
  have hQ := adjacent_pair_protector hpy
  have hres (v : U) :
      v ∈ antineighborhood J ({p',y'} : Set U) ↔
      (v:V) ∈ R ∧ ¬ G.Adj (v:V) p ∧ ¬ G.Adj (v:V) y := by
    constructor
    · intro hv
      have hnp : (v:V) ≠ p := fun h => hv.1 (Or.inl (Subtype.ext h))
      have hvp : ¬ G.Adj (v:V) p := fun h => hv.2 p' (Or.inl rfl) (Or.inl h)
      have hvy : ¬ G.Adj (v:V) y := fun h => hv.2 y' (Or.inr rfl) (Or.inl h)
      have hvR : (v:V) ∈ R := by
        rcases hU v.property with hr|hs|ht|hz
        · exact hr
        · exact False.elim (hvp (hcl (Or.inl hs) (Or.inr hp) hnp))
        · exact False.elim (hvp (hcl (Or.inr ht) (Or.inr hp) hnp))
        · exact False.elim (hv.2 p' (Or.inl rfl) (Or.inr (Or.inr ⟨hz,hp⟩)))
      exact ⟨hvR,hvp,hvy⟩
    · rintro ⟨hvR,hvp,hvy⟩
      have hvT : (v:V) ∉ T := fun h => Set.disjoint_left.mp hR hvR (Or.inl h)
      have hvZ : (v:V) ∉ Z := fun h => Set.disjoint_left.mp hR hvR (Or.inr h)
      refine ⟨?_,?_⟩
      · rintro (h|h)
        · exact hvT ((congrArg Subtype.val h).symm ▸ hp)
        · exact hvZ ((congrArg Subtype.val h).symm ▸ hy)
      · intro z hz h
        rcases hz with hz|hz
        · subst z
          exact h.elim hvp (fun h => h.elim (fun h => hvT h.1) (fun h => hvZ h.1))
        · subst z
          exact h.elim hvy (fun h => h.elim (fun h => hvT h.1) (fun h => hvZ h.1))
  obtain ⟨q,hq,hqp,hqy⟩ := hnd
  have hn : (antineighborhood J ({p',y'} : Set U)).Nonempty :=
    ⟨⟨q,hq.1⟩,(hres _).2 ⟨hq.2,hqp,hqy⟩⟩
  obtain ⟨v,hv,hgood⟩ := (hsmall U J (card_lt_of_proper_restriction hproper) hJ).2
    _ hQ.1 hQ.2 hn
  obtain ⟨hvR,hvp,hvy⟩ := (hres v).1 hv
  exact ⟨v,hvR,hvp,hvy,bisimplicial_of_joinRestriction hgood
    (hfull v hvR hvp hvy) (hsafe v hvR hvp hvy)⟩

end EvenHoleFreeGraphs
