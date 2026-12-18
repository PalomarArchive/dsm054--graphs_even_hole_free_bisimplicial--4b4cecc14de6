module

public import EvenHoleFreeGraphs.Induction.Descent

/-! Deletion witnesses: deleting a vertex from a counterexample leaves a bad
vertex whose obstructions are claws through the deleted vertex, and proper
attachment supports. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Deleting a vertex `z` outside the protector, while leaving a nonempty
residual, gives a surviving vertex `m` adjacent to `z` with a claw
centred there. Every such claw has `z`
as a leaf. In the proof we choose `m` of minimum original degree among
residual vertices bisimplicial after deleting `z`; the statement records
only the obstruction properties needed by the subsequent arguments.

Manuscript statement: `lem:deletion`.
-/
theorem deletion_claw_witness {Q : Set V} {z : V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard ≤ 2))
    (hQn : Q.Nonempty) (hQc : CutConnected G Q)
    (hbad : ∀ w ∈ antineighborhood G Q, ¬ Bisimplicial G w)
    (hzQ : z ∉ Q)
    (hnd : (antineighborhood G Q \ ({z} : Set V)).Nonempty) :
    ∃ m ∈ antineighborhood G Q, m ≠ z ∧ G.Adj m z ∧
      (∃ b c, ClawAt G m z b c) ∧
      ∀ b c d, ClawAt G m b c d → b = z ∨ c = z ∨ d = z := by
  classical
  let S : Set V := {v | v ≠ z}
  let : Fintype S := Fintype.ofFinite S
  have hQS : Q ⊆ S := fun q hq he => hzQ (he ▸ hq)
  have hproper : ∃ w, w ∉ S := ⟨z,fun h => h rfl⟩
  have hndS : (S ∩ antineighborhood G Q).Nonempty := by
    obtain ⟨w,hw,hne⟩ := hnd
    exact ⟨w,hne,hw⟩
  obtain ⟨v,hv,hvgood⟩ := exists_restricted_witness hG hsmall hQ hQS hproper hndS
  let P (n : ℕ) : Prop := ∃ m : S, (m : V) ∈ antineighborhood G Q ∧
    Bisimplicial (G.induce S) m ∧ (G.neighborSet (m : V)).ncard = n
  have hex : ∃ n, P n := ⟨_,v,hv,hvgood,rfl⟩
  obtain ⟨m,hm,hgood,hdegree⟩ := Nat.find_spec hex
  have hmz : (m : V) ≠ z := m.property
  have hsee : G.Adj (m : V) z := by
    by_contra hn
    apply hbad m hm (bisimplicial_of_induce ?_ hgood)
    intro t ht he
    exact hn (he ▸ ht)
  have hfive : ¬ HasFiveWheel G (m : V) := by
    intro hwheel
    obtain ⟨w,hw,ha,hstrict⟩ :=
      fiveWheel_descent_in_counterexample hG hsmall hQn hQc hbad hm hwheel
    by_cases hwz : w = z
    · have hfull : G.neighborSet w \ ({(m : V)} : Set V) ⊆ S := by
        intro t ht he
        exact G.irrefl (show G.Adj w w from (he.trans hwz.symm) ▸ ht.1)
      exact hbad w hw (bisimplicial_of_dominated_restriction ha.ne.symm
        hstrict.1 hfull hgood)
    · let w' : S := ⟨w,hwz⟩
      have hne : w' ≠ m := fun he => ha.ne (congrArg Subtype.val he).symm
      have hgood' : Bisimplicial (G.induce S) w' :=
        bisimplicial_of_closed_subset hne (closed_subset_induce hstrict.1) hgood
      have hlt := Set.ncard_lt_ncard hstrict (Set.toFinite _)
      rw [closedNeighborhood_ncard,closedNeighborhood_ncard] at hlt
      have hle := Nat.find_min' hex
        (show P (G.neighborSet w).ncard from ⟨w',hw,hgood',rfl⟩)
      omega
  have hcl : ∃ b c d, ClawAt G (m : V) b c d := by
    by_contra hn
    exact hbad m hm (bisimplicial_of_no_claw_no_fiveWheel (squareFree_of_evenHoleFree hG) hn hfive)
  have hall : ∀ b c d, ClawAt G (m : V) b c d → b = z ∨ c = z ∨ d = z := by
    intro b c d hc
    by_contra hn
    have hb : b ∈ S := fun he => hn (Or.inl he)
    have hc' : c ∈ S := fun he => hn (Or.inr (Or.inl he))
    have hd : d ∈ S := fun he => hn (Or.inr (Or.inr he))
    let b' : S := ⟨b,hb⟩
    let c' : S := ⟨c,hc'⟩
    let d' : S := ⟨d,hd⟩
    obtain ⟨hbc,hbd,hcd,hmb,hmc,hmd,hnbc,hnbd,hncd⟩ := hc
    have hcl' : ClawAt (G.induce S) m b' c' d' :=
      ⟨fun he => hbc (congrArg Subtype.val he),
       fun he => hbd (congrArg Subtype.val he),
       fun he => hcd (congrArg Subtype.val he),
       hmb,hmc,hmd,hnbc,hnbd,hncd⟩
    exact not_bisimplicial_of_claw hcl' hgood
  refine ⟨m,hm,hmz,hsee,?_,hall⟩
  obtain ⟨b,c,d,h⟩ := hcl
  rcases hall b c d h with he|he|he
  · exact ⟨c,d,he ▸ h⟩
  · exact ⟨d,b,he ▸ h.rotate⟩
  · exact ⟨b,c,he ▸ h.rotate.rotate⟩


/-- Excluding claws with three attachment leaves forces every
attachment support to be proper. There is no support-properness
assumption in the deletion-witness argument.

Manuscript statement: `cor:proper-support`.
-/
theorem exists_missed_residual_of_no_attachment_claw {Q : Set V} {z : V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard ≤ 2))
    (hQn : Q.Nonempty) (hQc : CutConnected G Q)
    (hnd : (antineighborhood G Q).Nonempty)
    (hbad : ∀ w ∈ antineighborhood G Q, ¬ Bisimplicial G w)
    (hno : ∀ m ∈ antineighborhood G Q, ∀ b ∈ attachments G Q,
      ∀ c ∈ attachments G Q, ∀ d ∈ attachments G Q, ¬ ClawAt G m b c d)
    (hz : z ∈ attachments G Q) :
    ∃ w ∈ antineighborhood G Q, ¬ G.Adj z w := by
  classical
  have hzM : z ∉ antineighborhood G Q := by
    intro hm
    obtain ⟨q,hq,hzq⟩ := hz.2
    exact hm.2 q hq hzq
  have hnd' : (antineighborhood G Q \ ({z} : Set V)).Nonempty := by
    obtain ⟨w,hw⟩ := hnd
    exact ⟨w,hw,fun he => hzM (he ▸ hw)⟩
  obtain ⟨m,hm,_,_,⟨b,c,hcl⟩,_⟩ :=
    deletion_claw_witness hG hsmall hQ hQn hQc hbad hz.1 hnd'
  by_contra hn
  have hcomplete (w : V) (hw : w ∈ antineighborhood G Q) : G.Adj z w := by
    by_contra h
    exact hn ⟨w,hw,h⟩
  obtain ⟨_,_,_,_,hmb,hmc,hnb,hnc,_⟩ := id hcl
  have other_attachment (t : V) (hmt : G.Adj m t) (hnt : ¬ G.Adj z t) :
      t ∈ attachments G Q :=
    attachment_of_residual_neighbor hm hmt (fun ht => hnt (hcomplete t ht))
  exact hno m hm z hz b (other_attachment b hmb hnb)
    c (other_attachment c hmc hnc) hcl

end EvenHoleFreeGraphs
