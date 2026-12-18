module

public import EvenHoleFreeGraphs.Induction.LocalProtection

/-! Common counterexample reductions. They do not depend on the shape of the
protector. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A protected restriction whose residual is nonempty and whose residual vertices
keep their full neighbourhoods yields a bisimplicial residual vertex, contradicting
`hbad`. -/
theorem no_safe_protected_restriction {Q S : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard≤2))
    (hbad : ∀ v∈antineighborhood G Q, ¬ Bisimplicial G v)
    (hQS : Q⊆S) (hproper : ∃ w, w∉S)
    (hnd : (S∩antineighborhood G Q).Nonempty)
    (hfull : ∀ v∈S∩antineighborhood G Q, G.neighborSet v⊆S) : False := by
  obtain ⟨v,hv,hgood⟩ := exists_bisimplicial_of_retained_residual
    hG hsmall hQ hQS hproper hnd (fun _ h => h.2) hfull
  exact hbad v hv hgood

omit [Fintype V] in
/-- An attachment of `Q` is not in the antineighbourhood of `Q`. -/
theorem attachment_outside_residual {Q : Set V} {z : V}
    (hz : z∈attachments G Q) : z∉antineighborhood G Q := by
  intro hm
  obtain ⟨q,hq,hzq⟩ := hz.2
  exact hm.2 q hq hzq

/-- Manuscript statement: `lem:effective`.
-/
theorem effective_of_protected_counterexample {Q : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard≤2))
    (hnd : (antineighborhood G Q).Nonempty)
    (hbad : ∀ v∈antineighborhood G Q, ¬ Bisimplicial G v) :
    EffectiveAttachments G Q := by
  classical
  intro z hz
  by_contra hn
  let S : Set V := {v | v≠z}
  apply no_safe_protected_restriction (S := S) hG hsmall hQ hbad
  · intro q hq he
    exact hz.1 (he ▸ hq)
  · exact ⟨z,fun h => h rfl⟩
  · obtain ⟨m,hm⟩ := hnd
    exact ⟨m,fun he => attachment_outside_residual hz (he ▸ hm),hm⟩
  · intro m hm t ht he
    exact hn ⟨m,hm.2,(he ▸ ht).symm⟩

/-- Manuscript statement: `lem:effective`.
-/
theorem connected_of_protected_counterexample {Q : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard≤2))
    (hbad : ∀ v∈antineighborhood G Q, ¬ Bisimplicial G v) :
    CutConnected G (antineighborhood G Q) := by
  classical
  let M := antineighborhood G Q
  intro R hhit hclosed w hw
  by_contra hn
  let S : Set V := (M∩R)∪Mᶜ
  apply no_safe_protected_restriction (S := S) hG hsmall hQ hbad
  · exact fun q hq => Or.inr (fun hm => hm.1 hq)
  · exact ⟨w,fun h => h.elim (fun h => hn h.2) (fun h => h hw)⟩
  · obtain ⟨m,hm,hmR⟩ := hhit
    exact ⟨m,Or.inl ⟨hm,hmR⟩,hm⟩
  · intro m hm t ht
    have hmR : m∈R := hm.1.elim (fun h => h.2) (fun h => False.elim (h hm.2))
    by_cases htM : t∈M
    · exact Or.inl ⟨htM,hclosed m ⟨hm.2,hmR⟩ t htM ht⟩
    · exact Or.inr htM

/-- Localized clique protection with no additional component
hypothesis: retain only the protector and the closed neighbourhood
of the region. -/
theorem exists_bisimplicial_of_local_clique {Q D : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : G.IsClique Q) (hcard : Q.ncard≤2)
    (hDn : D.Nonempty) (hD : D⊆antineighborhood G Q)
    (hboundary : ∀ t, t∉D → HasContact G t D → t∈Q ∨ HasContact G t Q)
    (hproper : ∃ w, w∉Q ∧ w∉D ∧ ¬ HasContact G w D) :
    ∃ v∈D, Bisimplicial G v :=
  exists_bisimplicial_of_local_protector hG hsmall (Or.inr ⟨hQ,hcard⟩)
    hDn hD hboundary hproper

omit [Fintype V] in
/-- The two ends of an edge form a clique of size at most two. -/
theorem adjacent_pair_protector {x y : V} (hxy : G.Adj x y) :
    G.IsClique ({x,y} : Set V) ∧ ({x,y} : Set V).ncard≤2 := by
  constructor
  · intro a ha b hb hne
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact False.elim (hne (ha.trans hb.symm))
    · rw [ha,hb]
      exact hxy
    · rw [ha,hb]
      exact hxy.symm
    · exact False.elim (hne (ha.trans hb.symm))
  · rw [Set.ncard_pair hxy.ne]

omit [Fintype V] in
/-- The two ends of an edge are cut-connected. -/
theorem adjacent_pair_connected {x y : V} (hxy : G.Adj x y) :
    CutConnected G ({x,y} : Set V) := by
  exact (cutConnected_singleton y).insert_contact ⟨y,rfl,hxy⟩

end EvenHoleFreeGraphs
