module

public import EvenHoleFreeGraphs.Core.CyclicGeometry
public import EvenHoleFreeGraphs.Core.JoinedPathCertificate
public import EvenHoleFreeGraphs.Core.PathReversal

/-! Closing an induced arc through an outside vertex is the singleton
case of the common exact-support joined-path certificate. Both contact
parity and hole replacement use this result. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The induced path on an arc has exactly that arc as its support,
including the possible repeated cycle index n at its right endpoint. -/
theorem inducedPath_of_arc_support {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) (hspan : r+2 ≤ n+l) :
    (inducedPath_of_arc hn f ha hlr hr hspan).support =
      holeArc (by omega : 0 < n) f l r := by
  let p := inducedPath_of_arc hn f ha hlr hr hspan
  have hlen : p.length = r-l := rfl
  have hidx (i : ℕ) (hi : i ≤ p.length) :
      p.vertexAt i = arcVertex (by omega : 0 < n) f (l+i) :=
    inducedPath_of_arc_vertexAt hn f ha hlr hr hspan hi
  ext x
  change x ∈ p.support ↔ x ∈ holeArc _ f l r
  rw [p.mem_support_iff_index]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨l+i,by omega,by omega,(hidx i hi).symm.trans he⟩
  · rintro ⟨i,hi,hir,he⟩
    have hb : i-l ≤ p.length := by omega
    refine ⟨i-l,hb,?_⟩
    rw [hidx (i-l) hb, Nat.add_sub_of_le hi]
    exact he


omit [Fintype V] in
/-- Read an arc with specified exterior contacts as an ordinary induced
path. The orientation selects which contact is first; the exact support
and length are independent of orientation. The arc may be a singleton. -/
theorem exists_contacted_arc_path {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) (hspan : r+2 ≤ n+l)
    (rev : Bool) {x y : V}
    (hxc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj x (arcVertex (by omega : 0<n) f i) ↔ i=(if rev then r else l)))
    (hyc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj y (arcVertex (by omega : 0<n) f i) ↔ i=(if rev then l else r))) :
    ∃ a b, ∃ Q : InducedPath G a b, Q.length=r-l ∧
      Q.support=holeArc (by omega : 0<n) f l r ∧
      (∀ i ≤ Q.length, G.Adj x (Q.vertexAt i) ↔ i=0) ∧
      (∀ i ≤ Q.length, G.Adj y (Q.vertexAt i) ↔ i=Q.length) := by
  let P := inducedPath_of_arc hn f ha hlr hr hspan
  have hL : P.length=r-l := rfl
  have hS : P.support=holeArc (by omega : 0<n) f l r :=
    inducedPath_of_arc_support hn f ha hlr hr hspan
  have hidx (i : ℕ) (hi : i ≤ P.length) :
      P.vertexAt i=arcVertex (by omega : 0<n) f (l+i) :=
    inducedPath_of_arc_vertexAt hn f ha hlr hr hspan hi
  cases rev
  · refine ⟨_,_,P,hL,hS,?_,?_⟩
    · intro i hi
      rw [hidx i hi,hxc _ (by omega) (by omega)]
      change l+i=l ↔ i=0
      omega
    · intro i hi
      rw [hidx i hi,hyc _ (by omega) (by omega)]
      change l+i=r ↔ i=P.length
      omega
  · refine ⟨_,_,P.reverse,hL,P.reverse_support.trans hS,?_,?_⟩
    · intro i hi
      change i ≤ P.length at hi
      rw [P.reverse_vertexAt hi,hidx _ (by omega),hxc _ (by omega) (by omega)]
      change l+(P.length-i)=r ↔ i=0
      omega
    · intro i hi
      change i ≤ P.length at hi
      rw [P.reverse_vertexAt hi,hidx _ (by omega),hyc _ (by omega) (by omega)]
      change l+(P.length-i)=l ↔ i=P.length
      omega

omit [Fintype V] in
/-- If an outside vertex sees precisely the two ends of a nontrivial
induced arc, closing that arc produces a hole of the exact length and
support. This certificate also permits an arc ending at index n. -/
theorem closed_arc_hole_exact {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {b : V} (hb : b ∉ Set.range f) {l r : ℕ}
    (hlr : l+2 ≤ r) (hr : r ≤ n) (hspan : r+2 ≤ n+l)
    (hc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj b (arcVertex (by omega : 0<n) f i) ↔ i=l ∨ i=r)) :
    IsHoleOfLength G (r-l+2) (insert b (holeArc (by omega : 0<n) f l r)) := by
  let p := inducedPath_of_arc hn f ha (by omega : l ≤ r) hr hspan
  have hlen : p.length = r-l := rfl
  have hidx (i : ℕ) (hi : i ≤ p.length) :
      p.vertexAt i = arcVertex (by omega : 0 < n) f (l+i) :=
    inducedPath_of_arc_vertexAt hn f ha (by omega : l ≤ r) hr hspan hi
  have hout : b ∉ p.support := by
    intro h
    obtain ⟨i,hi,he⟩ := p.mem_support_iff_index.mp h
    rw [hidx i hi] at he
    exact hb ⟨arcIndex (by omega) (l+i),he⟩
  have hcontact (i : ℕ) (hi : i ≤ p.length) :
      G.Adj (p.vertexAt i) b ↔ i=0 ∨ i=p.length := by
    rw [hidx i hi, G.symm.iff, hc (l+i) (by omega) (by omega)]
    omega
  have hh := closed_path_hole_exact p (by omega) hout hcontact
  have hs : p.support = holeArc (by omega : 0<n) f l r :=
    inducedPath_of_arc_support hn f ha (by omega : l ≤ r) hr hspan
  rw [hs,hlen] at hh
  exact hh

end EvenHoleFreeGraphs
