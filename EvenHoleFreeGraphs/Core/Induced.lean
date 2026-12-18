module

public import EvenHoleFreeGraphs.Defs
public import Mathlib.Tactic

/-! Induced restrictions of even-hole-free graphs, and the smaller-order
induction hypothesis applied to them. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The EHF property is hereditary under induced restriction. -/
theorem evenHoleFree_induce (hG : EvenHoleFree G) (S : Set V) :
    EvenHoleFree (G.induce S) := by
  intro k hk H hH
  obtain ⟨hn, f, _, hf⟩ := hH
  let e : Fin (2 * k) ↪ V := f.trans ⟨Subtype.val, Subtype.val_injective⟩
  exact hG k hk (Set.range e) ⟨hn, e, rfl, hf⟩

omit [Fintype V] in
/-- Pull a two-clique cover back from an induced restriction to
exactly the retained part of the original neighbourhood. -/
theorem retained_neighborhood_cover {S : Set V} {v : S}
    (hb : Bisimplicial (G.induce S) v) :
    ∃ A B : Set V, G.IsClique A ∧ G.IsClique B ∧
      G.neighborSet (v : V) ∩ S = A ∪ B := by
  obtain ⟨C,D,hC,hD,he⟩ := hb
  have himage (T : Set S) (hT : (G.induce S).IsClique T) :
      G.IsClique (Subtype.val '' T) := by
    rintro x ⟨x',hx',rfl⟩ y ⟨y',hy',rfl⟩ hne
    exact hT hx' hy' (fun h => hne (congrArg Subtype.val h))
  refine ⟨Subtype.val '' C,Subtype.val '' D,himage C hC,himage D hD,?_⟩
  ext w
  constructor
  · intro hw
    let w' : S := ⟨w,hw.2⟩
    have hw' : w' ∈ (G.induce S).neighborSet v := hw.1
    rw [he] at hw'
    rcases hw' with hw' | hw'
    · exact Or.inl ⟨w',hw',rfl⟩
    · exact Or.inr ⟨w',hw',rfl⟩
  · rintro (⟨w',hw',rfl⟩ | ⟨w',hw',rfl⟩)
    · have h : w' ∈ (G.induce S).neighborSet v := by
        rw [he]
        exact Or.inl hw'
      exact ⟨h,w'.property⟩
    · have h : w' ∈ (G.induce S).neighborSet v := by
        rw [he]
        exact Or.inr hw'
      exact ⟨h,w'.property⟩

omit [Fintype V] in
/-- A witness lifts whenever all its original neighbours are retained. -/
theorem bisimplicial_of_induce {S : Set V} {v : S}
    (hfull : G.neighborSet (v : V) ⊆ S)
    (hb : Bisimplicial (G.induce S) v) : Bisimplicial G (v : V) := by
  obtain ⟨A,B,hA,hB,hcover⟩ := retained_neighborhood_cover hb
  have he : G.neighborSet (v : V) ∩ S = G.neighborSet (v : V) := by
    ext t
    exact ⟨fun h => h.1,fun h => ⟨h,hfull h⟩⟩
  exact ⟨A,B,hA,hB,he.symm.trans hcover⟩

omit [Fintype V] in
/-- Restrict an induced hole to a vertex set containing it. -/
theorem hole_induce {S H : Set V} (hH : IsHole G H) (hS : H ⊆ S) :
    IsHole (G.induce S) {x : S | (x : V) ∈ H} := by
  obtain ⟨n, hn, f, hr, hf⟩ := hH
  have hm (i : Fin n) : f i ∈ S := hS (by
    rw [← hr]
    exact ⟨i, rfl⟩)
  let e : Fin n ↪ S :=
    ⟨fun i => ⟨f i, hm i⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  refine ⟨n, hn, e, ?_, hf⟩
  ext x
  constructor
  · rintro ⟨i, hi⟩
    change (x : V) ∈ H
    rw [← hr]
    exact ⟨i, congrArg Subtype.val hi⟩
  · intro hx
    change (x : V) ∈ H at hx
    rw [← hr] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Subtype.ext hi⟩

omit [Fintype V] in
/-- Restricting the ambient graph preserves the antineighbourhood of a
retained protected set, intersected with the retained vertices. -/
theorem antineighborhood_induce_iff {S H : Set V} (hS : H ⊆ S) (v : S) :
    v ∈ antineighborhood (G.induce S) {x : S | (x : V) ∈ H} ↔
      (v : V) ∈ antineighborhood G H := by
  constructor
  · intro hv
    exact ⟨hv.1, fun h hh => hv.2 ⟨h, hS hh⟩ hh⟩
  · intro hv
    exact ⟨hv.1, fun h hh => hv.2 h hh⟩

/-- The cardinality certificate used by all proper induced restrictions. -/
theorem card_lt_of_proper_restriction {S : Set V} [Fintype S]
    (hproper : ∃ w, w ∉ S) : Fintype.card S < Fintype.card V := by
  obtain ⟨w,hw⟩ := hproper
  exact Fintype.card_subtype_lt (p := (· ∈ S)) hw

/-- A retained small clique is still a small clique in the restriction. -/
theorem small_clique_induce {Q S : Set V}
    (hQ : G.IsClique Q) (hcard : Q.ncard ≤ 2) :
    (G.induce S).IsClique {q : S | (q : V) ∈ Q} ∧
      ({q : S | (q : V) ∈ Q} : Set S).ncard ≤ 2 := by
  constructor
  · intro x hx y hy hne
    exact hQ hx hy (fun h => hne (Subtype.ext h))
  · exact (Set.ncard_le_ncard_of_injOn Subtype.val
      (fun q (hq : q ∈ ({q : S | (q : V) ∈ Q} : Set S)) => hq)
      Subtype.val_injective.injOn).trans hcard

/-- A protector retained by a proper restriction supplies a witness
through the actual smaller-order induction hypothesis. Unlike lifting
lemmas, this does not require its full original neighbourhood. -/
theorem exists_restricted_witness {Q S : Set V} [Fintype S]
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard ≤ 2))
    (hQS : Q ⊆ S) (hproper : ∃ z, z ∉ S)
    (hnd : (S ∩ antineighborhood G Q).Nonempty) :
    ∃ m : S, (m : V) ∈ antineighborhood G Q ∧ Bisimplicial (G.induce S) m := by
  let Q' : Set S := {q | (q : V) ∈ Q}
  obtain ⟨m,hmS,hmQ⟩ := hnd
  let m' : S := ⟨m,hmS⟩
  have hnd' : (antineighborhood (G.induce S) Q').Nonempty :=
    ⟨m',(antineighborhood_induce_iff hQS m').2 hmQ⟩
  have hs := hsmall S (G.induce S) (card_lt_of_proper_restriction hproper)
    (evenHoleFree_induce hG S)
  have hw : ∃ v ∈ antineighborhood (G.induce S) Q', Bisimplicial (G.induce S) v := by
    rcases hQ with hh | ⟨hc,hcard⟩
    · exact hs.1 Q' (hole_induce hh hQS) hnd'
    · have hcl := small_clique_induce (S := S) hc hcard
      exact hs.2 Q' hcl.1 hcl.2 hnd'
  obtain ⟨v,hv,hgood⟩ := hw
  exact ⟨v,(antineighborhood_induce_iff hQS v).1 hv,hgood⟩

/-- A smaller-order witness lifts whenever every surviving eligible vertex
lies in the desired set and retains its full neighbourhood. Equality of
the residual with the desired set is not required. -/
theorem exists_bisimplicial_of_retained_residual {Q S C : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard ≤ 2))
    (hQS : Q ⊆ S) (hproper : ∃ w, w ∉ S)
    (hnd : (S ∩ antineighborhood G Q).Nonempty)
    (hres : S ∩ antineighborhood G Q ⊆ C)
    (hfull : ∀ v ∈ S ∩ antineighborhood G Q, G.neighborSet v ⊆ S) :
    ∃ v ∈ C, Bisimplicial G v := by
  classical
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨v,hv,hgood⟩ := exists_restricted_witness hG hsmall hQ hQS hproper hnd
  have hm : (v : V) ∈ S ∩ antineighborhood G Q := ⟨v.property,hv⟩
  exact ⟨v,hres hm,bisimplicial_of_induce (hfull v hm) hgood⟩

/-- Exact-residual form of the common smaller-order lifting lemma. -/
theorem exists_bisimplicial_of_admissible_restriction {Q C S : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q ∨ (G.IsClique Q ∧ Q.ncard ≤ 2))
    (hC : C.Nonempty) (hCS : C ⊆ S) (hQS : Q ⊆ S)
    (hproper : ∃ w, w ∉ S)
    (hres : ∀ v ∈ S, v ∈ antineighborhood G Q ↔ v ∈ C)
    (hfull : ∀ v ∈ C, G.neighborSet v ⊆ S) :
    ∃ v ∈ C, Bisimplicial G v := by
  obtain ⟨c,hc⟩ := hC
  exact exists_bisimplicial_of_retained_residual hG hsmall hQ hQS hproper
    ⟨c,hCS hc,(hres c (hCS hc)).2 hc⟩
    (fun v hv => (hres v hv.1).1 hv.2)
    (fun v hv => hfull v ((hres v hv.1).1 hv.2))

/-- A nonempty part of the antineighbourhood of Q closed under all
edges inside that antineighbourhood. It need not be connected. -/
structure ProtectedRegion (G : SimpleGraph V) (Q C : Set V) : Prop where
  nonempty : C.Nonempty
  subset : C ⊆ antineighborhood G Q
  closed : ∀ c ∈ C, ∀ w ∈ antineighborhood G Q, G.Adj c w → w ∈ C

omit [Fintype V] in
/-- The canonical restriction retains all nonresidual vertices and
exactly the chosen protected region among residual vertices. -/
theorem ProtectedRegion.restriction_data {Q C : Set V}
    (hr : ProtectedRegion G Q C) :
    let S : Set V := C ∪ (antineighborhood G Q)ᶜ
    C ⊆ S ∧ Q ⊆ S ∧
      (∀ v ∈ S, v ∈ antineighborhood G Q ↔ v ∈ C) ∧
      (∀ v ∈ C, G.neighborSet v ⊆ S) := by
  dsimp only
  refine ⟨fun _ h => Or.inl h,?_,?_,?_⟩
  · intro q hq
    exact Or.inr (fun h => h.1 hq)
  · intro v hv
    exact ⟨fun h => hv.elim id (fun hn => False.elim (hn h)),fun h => hr.subset h⟩
  · intro v hv w hw
    by_cases h : w ∈ antineighborhood G Q
    · exact Or.inl (hr.closed v hv w h hw)
    · exact Or.inr h

omit [Fintype V] in
/-- If the antineighbourhood of `Q` has a vertex outside `C`, the canonical
restriction omits some vertex. -/
theorem ProtectedRegion.restriction_proper {Q C : Set V}
    (hother : (antineighborhood G Q \ C).Nonempty) :
    ∃ w, w ∉ C ∪ (antineighborhood G Q)ᶜ := by
  obtain ⟨w,hw,hwC⟩ := hother
  exact ⟨w,fun h => h.elim hwC (fun hn => hn hw)⟩

/-- The protected-clique part of the smaller-graph hypothesis suffices whenever a proper induced restriction retains Q
and exactly C as its antineighbourhood, and retains every neighbour
of vertices in C. This permits a smaller ambient restriction than
the entire closed neighbourhood of Q. -/
theorem exists_bisimplicial_of_smaller_restriction {Q C S : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : G.IsClique Q) (hcard : Q.ncard ≤ 2)
    (hC : C.Nonempty) (hCS : C ⊆ S) (hQS : Q ⊆ S)
    (hproper : ∃ w, w ∉ S)
    (hres : ∀ v ∈ S, v ∈ antineighborhood G Q ↔ v ∈ C)
    (hfull : ∀ v ∈ C, G.neighborSet v ⊆ S) :
    ∃ v ∈ C, Bisimplicial G v :=
  exists_bisimplicial_of_admissible_restriction hG hsmall (Or.inr ⟨hQ,hcard⟩)
    hC hCS hQS hproper hres hfull

/-- A proper residual region has a witness using only the original
induction hypothesis. A second residual vertex outside C certifies
that the canonical induced restriction is strictly smaller. -/
theorem ProtectedRegion.exists_bisimplicial_smaller {Q C : Set V}
    (hr : ProtectedRegion G Q C) (hG : EvenHoleFree G)
    (hsmall : SmallerGraphs V) (hQ : G.IsClique Q) (hcard : Q.ncard ≤ 2)
    (hother : (antineighborhood G Q \ C).Nonempty) :
    ∃ v ∈ C, Bisimplicial G v := by
  obtain ⟨hCS,hQS,hres,hfull⟩ := hr.restriction_data
  exact exists_bisimplicial_of_smaller_restriction hG hsmall hQ hcard
    hr.nonempty hCS hQS (ProtectedRegion.restriction_proper hother) hres hfull

end EvenHoleFreeGraphs
