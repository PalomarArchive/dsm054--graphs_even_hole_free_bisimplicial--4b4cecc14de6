module

public import EvenHoleFreeGraphs.Core.Induced
public import EvenHoleFreeGraphs.Core.Connectivity
public import EvenHoleFreeGraphs.Core.Attachments
public import EvenHoleFreeGraphs.Construction.AnchoredRestoration

/-! The local restriction used by both protection conclusions.
Keep the protector and the closed neighbourhood of the region.
No boundary vertex is eligible in the smaller graph. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A local protector may be a hole or a clique of size at most two.
Only the choice of the smaller-order solver depends on its type.

Manuscript statement: `lem:local`.
-/
theorem exists_bisimplicial_of_local_protector {Q D : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard≤2))
    (hDn : D.Nonempty) (hD : D⊆antineighborhood G Q)
    (hboundary : ∀ t, t∉D → HasContact G t D →
      t∈Q ∨ HasContact G t Q)
    (hproper : ∃ w, w∉Q ∧ w∉D ∧ ¬ HasContact G w D) :
    ∃ v∈D, Bisimplicial G v := by
  let S : Set V := Q ∪ (D ∪ {t | HasContact G t D})
  have hCS : D⊆S := fun _ h => Or.inr (Or.inl h)
  have hQS : Q⊆S := fun _ h => Or.inl h
  have hfull (v : V) (hv : v∈D) : G.neighborSet v⊆S :=
    fun t ht => Or.inr (Or.inr ⟨v,hv,ht.symm⟩)
  have hres (v : V) (hv : v∈S) : v∈antineighborhood G Q ↔ v∈D := by
    refine ⟨?_,fun h => hD h⟩
    intro h
    rcases hv with hq|(hd|hc)
    · exact False.elim (h.1 hq)
    · exact hd
    · by_contra hn
      rcases hboundary v hn hc with ht|⟨q,hq,hvq⟩
      · exact h.1 ht
      · exact h.2 q hq hvq
  obtain ⟨w,hwQ,hwD,hwN⟩ := hproper
  have hp : ∃ w, w∉S :=
    ⟨w,fun h => h.elim hwQ (fun h => h.elim hwD hwN)⟩
  exact exists_bisimplicial_of_admissible_restriction hG hsmall hQ
    hDn hCS hQS hp hres hfull

/-- Hole specialization of the common local protector lemma. -/
theorem exists_bisimplicial_of_local_hole {Q D : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hQ : IsHole G Q)
    (hDn : D.Nonempty) (hD : D⊆antineighborhood G Q)
    (hboundary : ∀ t, t∉D → HasContact G t D →
      t∈Q ∨ HasContact G t Q)
    (hproper : ∃ w, w∉Q ∧ w∉D ∧ ¬ HasContact G w D) :
    ∃ v∈D, Bisimplicial G v :=
  exists_bisimplicial_of_local_protector hG hsmall (Or.inl hQ)
    hDn hD hboundary hproper

/-- A protecting set that dominates the old attachment boundary
reduces the problem to the original residual. The same restriction
works for a hole and for a clique of size at most two.

Manuscript statement: `lem:replacement`.
-/
theorem no_safe_protecting_set {H Q : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard ≤ 2))
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (hproper : (H \ Q).Nonempty)
    (hcover : ∀ v ∈ attachments G H, v ∉ antineighborhood G Q)
    (hnd : (antineighborhood G H ∩ antineighborhood G Q).Nonempty) :
    False := by
  let S : Set V := Hᶜ ∪ Q
  have hres : S ∩ antineighborhood G Q ⊆ antineighborhood G H := by
    intro v hv
    have hvH : v ∉ H := hv.1.elim id (fun h => False.elim (hv.2.1 h))
    refine ⟨hvH,?_⟩
    intro x hx hadj
    exact hcover v ⟨hvH,x,hx,hadj⟩ hv.2
  obtain ⟨w,hwH,hwQ⟩ := hproper
  obtain ⟨m,hmH,hmQ⟩ := hnd
  obtain ⟨v,hv,hgood⟩ := exists_bisimplicial_of_retained_residual
    (S := S) hG hsmall hQ (fun _ h => Or.inr h)
    ⟨w,fun h => h.elim (fun hh => hh hwH) hwQ⟩
    ⟨m,Or.inl hmH.1,hmQ⟩ hres
    (fun v hv x hx => Or.inl (fun hh => (hres hv).2 x hh hx))
  exact hbad v hv hgood

/-- A nonempty protector in a counterexample cannot have a clique
attachment boundary. A missed residual gives a singleton replacement;
otherwise the whole attachment clique is universally restorable.

Manuscript statement: `lem:clique-attachment-boundary`.
-/
theorem no_clique_attachment_boundary {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hHn : H.Nonempty) (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m)
    (hA : G.IsClique (attachments G H)) : False := by
  classical
  by_cases h : ∃ z ∈ attachments G H, ∃ m ∈ antineighborhood G H, ¬ G.Adj z m
  · obtain ⟨z,hz,m,hm,hmz⟩ := h
    obtain ⟨q,hq⟩ := hHn
    have hcover : ∀ v ∈ attachments G H,
        v ∉ antineighborhood G ({z} : Set V) := by
      intro v hv hvR
      exact hvR.2 z rfl (hA hv hz hvR.1)
    have hmR : m ∈ antineighborhood G ({z} : Set V) := by
      refine ⟨?_,?_⟩
      · intro he
        obtain ⟨t,ht,hzt⟩ := hz.2
        exact hm.2 t ht (he.symm ▸ hzt)
      · intro t ht hmt
        exact hmz ((show t=z from ht) ▸ hmt.symm)
    exact no_safe_protecting_set hG hsmall
      (Or.inr ⟨by simp,by simp⟩) hbad
      ⟨q,hq,fun (he : q ∈ ({z} : Set V)) => hz.1 (Set.mem_singleton_iff.mp he ▸ hq)⟩
      hcover ⟨m,hm,hmR⟩
  · have hcomplete (z : V) (hz : z ∈ attachments G H)
        (m : V) (hm : m ∈ antineighborhood G H) : G.Adj z m := by
      by_contra hn
      exact h ⟨z,hz,m,hm,hn⟩
    let M := antineighborhood G H
    let : Fintype M := Fintype.ofFinite M
    obtain ⟨q,hq⟩ := hHn
    obtain ⟨w,hw⟩ := hnd
    have hlt : Fintype.card M < Fintype.card V :=
      card_lt_of_proper_restriction ⟨q,fun h => h.1 hq⟩
    have hMnd : (antineighborhood (G.induce M) (∅ : Set M)).Nonempty :=
      ⟨⟨w,hw⟩,by simp [antineighborhood]⟩
    obtain ⟨v,_,hgood⟩ := (hsmall M (G.induce M) hlt (evenHoleFree_induce hG M)).2
      ∅ (by simp) (by simp) hMnd
    have hremoved (a : V) (ha : a ∈ G.neighborSet (v : V) \ M) :
        a ∈ attachments G H :=
      attachment_of_residual_neighbor v.property ha.1 ha.2
    apply hbad v v.property
    exact bisimplicial_of_universal_clique_restoration hgood
      (fun a ha b hb hne => hA (hremoved a ha) (hremoved b hb) hne)
      (fun a ha b hb => hcomplete a (hremoved a ha) b hb.2)

end EvenHoleFreeGraphs
