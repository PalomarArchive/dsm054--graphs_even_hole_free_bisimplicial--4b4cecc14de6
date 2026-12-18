module

public import EvenHoleFreeGraphs.Construction.CliqueInterface
public import EvenHoleFreeGraphs.Construction.CliqueJoinGraph

/-! Exact single-row criterion for completing a clique to a set.
The two-interface-vertex row is automatic: both interface vertices see the
whole joined set, so a new edge on a hole containing both would be a chord. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Only exterior paths whose endpoint closure uses a genuinely
new edge must be checked. All paths have support outside T. -/
def CliqueJoinExteriorParity (G : SimpleGraph V) (T Z : Set V) : Prop :=
  ∀ t ∈ T, ∀ {a b : V} (P : InducedPath G a b),
    P.support ⊆ Tᶜ → 2 ≤ P.length →
    (G.Adj t a ∨ a ∈ Z) → (G.Adj t b ∨ b ∈ Z) →
    ¬ (G.Adj t a ∧ G.Adj t b) →
    (∀ v ∈ P.interior, ¬ G.Adj t v ∧ v ∉ Z) →
    P.length % 2 = 1

omit [Fintype V] in
/-- Uniform completion of a clique to any disjoint set is EHF
exactly when the genuinely new single-interface closures are odd.
This is a specialization of the arbitrary clique-interface theorem,
not a new enumeration of the possible types of holes.

Manuscript statement: `lem:clique-completion`.
-/
theorem cliqueJoin_evenHoleFree_iff_exteriorParity {T Z : Set V}
    (hG : EvenHoleFree G) (hd : Disjoint T Z)
    (hT : G.IsClique T) :
    EvenHoleFree (cliqueJoinGraph G T Z hd) ↔
      CliqueJoinExteriorParity G T Z := by
  classical
  let J := cliqueJoinGraph G T Z hd
  have hcl : J.IsClique T := fun a ha b hb hne => Or.inl (hT ha hb hne)
  have hsame (a b : V) (ha : a ∉ T) (hb : b ∉ T) :
      G.Adj a b ↔ J.Adj a b := by
    constructor
    · exact Or.inl
    · rintro (h|h|h)
      · exact h
      · exact False.elim (ha h.1)
      · exact False.elim (hb h.2)
  have hsee (t : V) (ht : t ∈ T) (v : V) (hv : v ∉ T) :
      J.Adj t v ↔ G.Adj t v ∨ v ∈ Z := by
    constructor
    · rintro (h|h|h)
      · exact Or.inl h
      · exact Or.inr h.2
      · exact False.elim (hv h.2)
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨ht,h⟩)
  have hE : EvenHoleFree (J.induce Tᶜ) := by
    intro k hk H hH
    obtain ⟨hn,f,_,ha⟩ := hH
    let e : Fin (2*k) ↪ V := f.trans ⟨Subtype.val,Subtype.val_injective⟩
    apply hG k hk (Set.range e)
    refine ⟨hn,e,rfl,?_⟩
    intro i j
    exact (hsame _ _ (f i).property (f j).property).trans (ha i j)
  have hends {E : SimpleGraph V} {a b : V} (P : InducedPath E a b)
      (hPS : P.support ⊆ Tᶜ) : a ∉ T ∧ b ∉ T :=
    ⟨hPS (P.mem_support_iff_index.mpr ⟨0,Nat.zero_le _,P.vertexAt_zero⟩),
     hPS (P.mem_support_iff_index.mpr ⟨P.length,le_rfl,P.vertexAt_last⟩)⟩
  have hinter {E : SimpleGraph V} {a b v : V} (P : InducedPath E a b)
      (hv : v ∈ P.interior) : v ∈ P.support := by
    obtain ⟨i,_,_,he⟩ := hv
    exact ⟨i,he⟩
  constructor
  · intro hJ t ht a b P hPS hL hta htb _ hmiss
    obtain ⟨Q,hQL,hQS,hQI⟩ := P.transfer_same_support (G:=J)
      (fun a ha b hb => (hsame a b (hPS ha) (hPS hb)).symm)
    have hQS' : Q.support ⊆ Tᶜ := by rw [hQS]; exact hPS
    obtain ⟨haT,hbT⟩ := hends P hPS
    have hpar := (EvenHoleFree.cliqueInterfaceParity hJ hcl).single t ht
      Q hQS' (by omega) ((hsee t ht a haT).2 hta)
      ((hsee t ht b hbT).2 htb) (by
        intro v hv hv'
        have hvP : v ∈ P.interior := hQI ▸ hv
        have hvT := hPS (hinter P hvP)
        exact ((hsee t ht v hvT).1 hv').elim (hmiss v hvP).1 (hmiss v hvP).2)
    omega
  · intro hpar
    apply cliqueInterface_evenHoleFree hcl hE
    constructor
    · intro t ht a b Q hQS hL hta htb hmiss
      obtain ⟨P,hPL,hPS,hPI⟩ := Q.transfer_same_support (G:=G)
        (fun a ha b hb => hsame a b (hQS ha) (hQS hb))
      have hPS' : P.support ⊆ Tᶜ := by rw [hPS]; exact hQS
      obtain ⟨haT,hbT⟩ := hends P hPS'
      have hmiss' (v : V) (hv : v ∈ P.interior) :
          ¬ G.Adj t v ∧ v ∉ Z := by
        have hvQ : v ∈ Q.interior := hPI ▸ hv
        have hvT := hPS' (hinter P hv)
        exact ⟨fun h => hmiss v hvQ ((hsee t ht v hvT).2 (Or.inl h)),
          fun h => hmiss v hvQ ((hsee t ht v hvT).2 (Or.inr h))⟩
      by_cases hold : G.Adj t a ∧ G.Adj t b
      · have hp := inducedPath_sector_odd hG P (by omega)
          hold.1.symm hold.2 (fun h => hPS' (hinter P h) ht)
          (fun v hv => (hmiss' v hv).1)
        omega
      · have hp := hpar t ht P hPS' (by omega)
          ((hsee t ht a haT).1 hta) ((hsee t ht b hbT).1 htb) hold hmiss'
        omega
    · -- A two-vertex interface closure uses no new edge.
      intro t ht u hu hne a b Q hQS hL hleft hright
      have hab : a ≠ b := Q.endpoints_ne_of_pos (by omega)
      have hnoZ (v : V) (hv : v ∈ Q.support) : v ∉ Z := by
        intro hvZ
        have he := (hleft v hv).1 (Or.inr (Or.inr ⟨hvZ,ht⟩))
        have hf := (hright v hv).1 (Or.inr (Or.inr ⟨hvZ,hu⟩))
        exact hab (he.symm.trans hf)
      obtain ⟨P,hPL,hPS,_⟩ := Q.transfer_same_support (G:=G)
        (fun a ha b hb => hsame a b (hQS ha) (hQS hb))
      have hPS' : P.support ⊆ Tᶜ := by rw [hPS]; exact hQS
      have holdContact (v : V) (hv : v ∈ P.support) (w : V) :
          G.Adj v w ↔ J.Adj v w := by
        have hvQ : v ∈ Q.support := hPS ▸ hv
        constructor
        · exact Or.inl
        · rintro (h|h|h)
          · exact h
          · exact False.elim (hQS hvQ h.1)
          · exact False.elim (hnoZ v hvQ h.1)
      have hp := path_odd_closure_even hG P (by omega) (hT ht hu hne)
        (fun h => hPS' h ht) (fun h => hPS' h hu)
        (fun v hv => (holdContact v hv t).trans (hleft v (hPS ▸ hv)))
        (fun v hv => (holdContact v hv u).trans (hright v (hPS ▸ hv)))
      omega

end EvenHoleFreeGraphs
