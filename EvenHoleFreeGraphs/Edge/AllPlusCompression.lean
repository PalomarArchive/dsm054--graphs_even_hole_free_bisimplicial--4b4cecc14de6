module

public import EvenHoleFreeGraphs.Edge.AllPlusSupport
public import EvenHoleFreeGraphs.Induction.LocalProtection

/-! The all-plus case is impossible by local protection of a
residual region missed by a support vertex. No new marker is needed. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Protect an original edge au, with a nonuniversal exclusive
attachment a and u in its support. Every boundary of the residual
region missed by u contacts au.

Manuscript proof: `thm:edge-induction`.
-/
theorem EdgeCounterexampleData.all_plus_impossible {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hA : ¬ G.IsClique (edgeLeft G x y))
    (hplus : ∀ b ∈ edgeLeft G y x, b ∈ edgeOppositePlus G x y) : False := by
  classical
  obtain ⟨a,ha,_,_,_,_⟩ := edgeNonuniversal_pair hA
  obtain ⟨u,hu,hau⟩ := D.effective a (edgeLeft_attachment ha.1)
  have huU := edgeSupport_subset_union ha ⟨hau,hu⟩
  obtain ⟨b,hb⟩ := D.rightNonempty
  obtain ⟨_,_,_,_,_,hU⟩ := D.plus_fixed_partner hG hHole hbad hb (hplus b hb)
  let T : Set V := {v | v ∈ edgeResidual G x y ∧ v ≠ u ∧ ¬ G.Adj v u}
  have hT : T.Nonempty := by
    by_contra hn
    apply D.no_universal_residual hG hsmall hHole hbad
    refine ⟨u,hu,?_⟩
    intro v hv hne
    by_contra h
    exact hn ⟨v,hv,hne,fun h' => h h'.symm⟩
  have hTM : T ⊆ edgeResidual G x y := fun _ h => h.1
  have hTU (v : V) (hv : v ∈ T) : v ∉ edgeSupportUnion G x y :=
    fun h => hv.2.2 (hU h huU hv.2.1)
  have hmissA (c : V) (hc : c ∈ edgeNonuniversal G x y)
      (v : V) (hv : v ∈ T) : ¬ G.Adj c v :=
    fun h => hTU v hv ⟨hTM hv,c,hc,h.symm⟩
  have hD : T ⊆ antineighborhood G ({a,u} : Set V) := by
    intro v hv
    refine ⟨?_,?_⟩
    · rintro (he|he)
      · exact attachment_outside_residual (edgeLeft_attachment ha.1) (he ▸ hTM hv)
      · exact hv.2.1 he
    · rintro t (he|he)
      · exact he.symm ▸ (fun h => hmissA a ha v hv h.symm)
      · exact he.symm ▸ hv.2.2
  have hboundary (t : V) (ht : t ∉ T) (hc : HasContact G t T) :
      t ∈ ({a,u} : Set V) ∨ HasContact G t ({a,u} : Set V) := by
    obtain ⟨v,hv,htv⟩ := hc
    have htQ : t ∉ ({x,y} : Set V) := fun h => (hTM hv).2 t h htv.symm
    rcases edge_exterior_cases htQ with hm|hl|hr|hc
    · by_cases he : t=u
      · exact Or.inl (Or.inr he)
      · have had : G.Adj t u := by
          by_contra hn
          exact ht ⟨hm,he,hn⟩
        exact Or.inr ⟨u,Or.inr rfl,had⟩
    · by_cases h₀ : t ∈ edgeNonuniversal G x y
      · exact False.elim (hmissA t h₀ v hv htv)
      · exact Or.inr ⟨a,Or.inl rfl,root_adj_family
          (show t ∈ edgeRoots G x y from ⟨hl,h₀⟩) ha.1
          (fun he => h₀ (he.symm ▸ ha))⟩
    · exact Or.inr ⟨u,Or.inr rfl,(hplus t hr).2 u huU⟩
    · exact False.elim (hv.2.2
        (D.all_plus_common_support_complete hG hsmall hHole hbad hplus hc
          ⟨htv,hTM hv⟩ u huU))
  have hxQ : x ∉ ({a,u} : Set V) := by
    rintro (he|he)
    · exact ha.1.1 (Or.inl he.symm)
    · exact (edgeResidual_data hu).1 he.symm
  have hxT : x ∉ T := fun h => (hTM h).1 (Or.inl rfl)
  have hxN : ¬ HasContact G x T := by
    rintro ⟨v,hv,hxv⟩
    exact (edgeResidual_data (hTM hv)).2.2.1 hxv.symm
  obtain ⟨v,hv,hgood⟩ := exists_bisimplicial_of_local_protector hG hsmall
    (Or.inr (adjacent_pair_protector hau)) hT hD hboundary ⟨x,hxQ,hxT,hxN⟩
  exact hbad v (hTM hv) hgood

end EvenHoleFreeGraphs
