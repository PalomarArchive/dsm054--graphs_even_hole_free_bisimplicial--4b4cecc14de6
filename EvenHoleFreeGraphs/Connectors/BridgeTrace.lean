module

public import EvenHoleFreeGraphs.Connectors.ContactParity
public import EvenHoleFreeGraphs.Core.IndexedConnector
public import EvenHoleFreeGraphs.Core.JoinedPathParity
public import EvenHoleFreeGraphs.Core.PathParity

/-! Closed-neighbourhood traces on induced paths. Equality is included
in a contact so that bridge endpoints on the backbone need no special
parity convention. This file establishes the local gap certificates. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A closed-neighbourhood contact, including a vertex of the path itself. -/
def InducedPath.closedContact {a b : V} (P : InducedPath G a b)
    (s : V) (i : ℕ) : Prop :=
  P.vertexAt i = s ∨ G.Adj s (P.vertexAt i)

omit [Fintype V] in
/-- A singleton closed trace on a nontrivial interval is external to
that interval: otherwise a neighbouring index is a second contact. -/
theorem InducedPath.singleton_trace_external {a b s : V}
    (P : InducedPath G a b) {l r k : ℕ} (hlr : l < r)
    (hr : r ≤ P.length)
    (hc : ∀ i, l ≤ i → i ≤ r → (P.closedContact s i ↔ i=k)) :
    ∀ i, l ≤ i → i ≤ r → P.vertexAt i ≠ s := by
  intro i hi hir he
  have hik := (hc i hi hir).1 (Or.inl he)
  by_cases hit : i < r
  · have hadj := (P.vertexAt_adj_iff (by omega : i ≤ P.length)
        (by omega : i+1 ≤ P.length)).2 (Or.inl rfl)
    rw [he] at hadj
    have h := (hc (i+1) (by omega) (by omega)).1 (Or.inr hadj)
    omega
  · have hadj := (P.vertexAt_adj_iff (by omega : i ≤ P.length)
        (by omega : i-1 ≤ P.length)).2 (Or.inr (by omega))
    rw [he] at hadj
    have h := (hc (i-1) (by omega) (by omega)).1 (Or.inr hadj)
    omega

/-- The interior of the bridge is outside the selected backbone
interval and misses it except possibly at bridge endpoints. -/
def BridgeCleanOn {a b s t : V} (P : InducedPath G a b)
    (B : InducedPath G s t) (l r : ℕ) : Prop :=
  ∀ i, l ≤ i → i ≤ r → P.vertexAt i ∉ B.interior ∧
    (P.vertexAt i ≠ s → P.vertexAt i ≠ t →
      ∀ z ∈ B.interior, ¬ G.Adj z (P.vertexAt i))

omit [Fintype V] in
/-- Mixed consecutive contacts close through the bridge.
The bridge may have length one; the backbone endpoints may globally
belong to the bridge, but not on this mixed gap. -/
theorem InducedPath.mixed_contact_gap_odd {a b s t : V}
    (P : InducedPath G a b) (B : InducedPath G s t)
    (hG : EvenHoleFree G) (hp : 1 ≤ B.length)
    {l r : ℕ} (hlr : l < r) (hr : r ≤ P.length)
    (hclean : BridgeCleanOn P B l r)
    (hs : ∀ i, l ≤ i → i ≤ r → (P.closedContact s i ↔ i=l))
    (ht : ∀ i, l ≤ i → i ≤ r → (P.closedContact t i ↔ i=r)) :
    (r-l+B.length)%2=1 := by
  have hse := P.singleton_trace_external hlr hr hs
  have hte := P.singleton_trace_external hlr hr ht
  have hsa (i : ℕ) (hi : l ≤ i) (hir : i ≤ r) :
      G.Adj s (P.vertexAt i) ↔ i=l := by
    have h := hs i hi hir
    change (P.vertexAt i = s ∨ G.Adj s (P.vertexAt i)) ↔ i=l at h
    simpa [hse i hi hir] using h
  have hta (i : ℕ) (hi : l ≤ i) (hir : i ≤ r) :
      G.Adj t (P.vertexAt i) ↔ i=r := by
    have h := ht i hi hir
    change (P.vertexAt i = t ∨ G.Adj t (P.vertexAt i)) ↔ i=r at h
    simpa [hte i hi hir] using h
  have hodd := joined_paths_odd hG B hp (fun i => P.vertexAt (l+i)) (r-l)
    (by
      intro i hi j hj he
      have h := P.vertexAt_inj (by omega : l+i ≤ P.length)
        (by omega : l+j ≤ P.length) he
      omega)
    (by
      intro i hi j hj
      rw [P.vertexAt_adj_iff (by omega : l+i ≤ P.length)
        (by omega : l+j ≤ P.length)]
      omega)
    (by
      intro i hi j hj he
      by_cases h0 : i=0
      · rw [h0,B.vertexAt_zero] at he
        exact hse _ (by omega) (by omega) he.symm
      by_cases hL : i=B.length
      · rw [hL,B.vertexAt_last] at he
        exact hte _ (by omega) (by omega) he.symm
      exact (hclean (l+j) (by omega) (by omega)).1
        (he ▸ B.vertexAt_interior (i:=i) (by omega) (by omega)))
    (by
      intro i hi j hj
      by_cases h0 : i=0
      · rw [h0,B.vertexAt_zero,hsa _ (by omega) (by omega)]
        omega
      by_cases hL : i=B.length
      · rw [hL,B.vertexAt_last,hta _ (by omega) (by omega)]
        omega
      have hI : B.vertexAt i ∈ B.interior :=
        B.vertexAt_interior (i:=i) (by omega) (by omega)
      have hmiss : ¬ G.Adj (B.vertexAt i) (P.vertexAt (l+j)) :=
        (hclean (l+j) (by omega) (by omega)).2
          (hse (l+j) (by omega) (by omega))
          (hte (l+j) (by omega) (by omega)) (B.vertexAt i) hI
      simp [h0,hL,hmiss])
  omega

omit [Fintype V] in
/-- An even bridge forces disjoint closed contact traces. -/
theorem InducedPath.even_bridge_no_shared_contact {a b s t : V}
    (P : InducedPath G a b) (B : InducedPath G s t)
    (hG : EvenHoleFree G) (hp : 1 ≤ B.length) (heven : B.length%2=0)
    {l r i : ℕ} (hclean : BridgeCleanOn P B l r)
    (hi : l ≤ i) (hir : i ≤ r)
    (hs : P.closedContact s i) (ht : P.closedContact t i) : False := by
  have hlong : 2 ≤ B.length := by omega
  have hne := B.endpoints_ne_of_pos hp
  have hno := B.endpoints_nonadjacent_of_two_le hlong
  have hse : P.vertexAt i ≠ s := by
    intro he
    rcases ht with h|h
    · exact hne (he.symm.trans h)
    · exact hno (he ▸ h).symm
  have hte : P.vertexAt i ≠ t := by
    intro he
    rcases hs with h|h
    · exact hne (h.symm.trans he)
    · exact hno (he ▸ h)
  have h := hclean i hi hir
  have hodd := inducedPath_sector_odd hG B hp (hs.resolve_left hse)
    (ht.resolve_left hte).symm h.1
    (fun z hz hAdj => h.2 hse hte z hz hAdj.symm)
  omega

end EvenHoleFreeGraphs
