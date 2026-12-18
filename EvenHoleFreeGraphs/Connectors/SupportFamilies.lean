module

public import EvenHoleFreeGraphs.Connectors.ConnectorContext
public import EvenHoleFreeGraphs.Core.Theta

/-! Complement connectivity and uniform support incidence for an
arbitrary attachment family. No protector-specific definitions occur here. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Members of `S` that have a nonadjacent partner in `S`. -/
def nonuniversalFamily (G : SimpleGraph V) (S : Set V) : Set V :=
  {a | a ∈ S ∧ ∃ b ∈ S, a≠b ∧ ¬ G.Adj a b}

omit [Fintype V] in
/-- Every nonuniversal member has a nonadjacent partner that is also nonuniversal. -/
theorem nonuniversalFamily_partner {S : Set V} {a : V}
    (ha : a ∈ nonuniversalFamily G S) :
    ∃ b ∈ nonuniversalFamily G S, a≠b ∧ ¬ G.Adj a b := by
  obtain ⟨b,hb,hne,hno⟩ := ha.2
  exact ⟨b,⟨hb,a,ha.1,hne.symm,fun h => hno h.symm⟩,hne,hno⟩

omit [Fintype V] in
/-- A member of `S` outside the nonuniversal family is adjacent to every other
member of `S`. -/
theorem root_adj_family {S : Set V} {r b : V}
    (hr : r ∈ S \ nonuniversalFamily G S) (hb : b ∈ S) (hne : r≠b) :
    G.Adj r b := by
  classical
  by_contra h
  exact hr.2 ⟨hr.1,b,hb,hne,h⟩

omit [Fintype V] in
/-- The nonuniversal family is connected in the nonadjacency sense: two separated
nonadjacent pairs would induce a square. -/
theorem nonuniversalFamily_connected {S : Set V}
    (hG : SquareFree G) : NonedgeConnected G (nonuniversalFamily G S) := by
  classical
  let A := nonuniversalFamily G S
  intro R hhit hclosed z hz
  by_contra hzR
  obtain ⟨x,hx,hxR⟩ := hhit
  obtain ⟨x',hx',hxx',hnxx'⟩ := hx.2
  obtain ⟨z',hz',hzz',hnzz'⟩ := hz.2
  have hx'A : x'∈A := ⟨hx',x,hx.1,hxx'.symm,fun h => hnxx' h.symm⟩
  have hz'A : z'∈A := ⟨hz',z,hz.1,hzz'.symm,fun h => hnzz' h.symm⟩
  have hx'R := hclosed x ⟨hx,hxR⟩ x' hx'A hxx' hnxx'
  have hz'R : z'∉R := fun h => hzR (hclosed z' ⟨hz'A,h⟩ z hz hzz'.symm (fun h => hnzz' h.symm))
  have cross (a b : V) (ha : a ∈ A) (haR : a ∈ R) (hb : b ∈ A) (hbR : b ∉ R) :
      G.Adj a b := by
    by_contra hn
    exact hbR (hclosed a ⟨ha,haR⟩ b hb (fun he => hbR (he ▸ haR)) hn)
  exact hG x z x' z' hxx' hzz'
    (cross x z hx hxR hz hzR)
    (cross x' z hx'A hx'R hz hzR).symm
    (cross x' z' hx'A hx'R hz'A hz'R)
    (cross x z' hx hxR hz'A hz'R).symm hnxx' hnzz'

omit [Fintype V] in
/-- Opposite support differences of adjacent vertices are anticomplete
by square exclusion, regardless of the region being considered.

Manuscript statement: `obs:opposite-differences`.
-/
theorem adjacent_support_differences_anticomplete (hG : SquareFree G)
    {M : Set V} {a b : V} (hab : G.Adj a b)
    (ha : a ∉ M) (hb : b ∉ M) :
    Anticomplete G (supportIn G M a \ supportIn G M b)
      (supportIn G M b \ supportIn G M a) := by
  intro u hu v hv huv
  exact hG a b v u (fun e => ha (e.symm ▸ hv.1.2))
    (fun e => hb (e.symm ▸ hu.1.2)) hab hv.1.1 huv.symm hu.1.1.symm
    (fun e => hv.2 ⟨e,hv.1.2⟩) (fun e => hu.2 ⟨e,hu.1.2⟩)

omit [Fintype V] in
/-- Uniform incidence follows from complete propagation across each
complement edge. This is independent of any graph completion.

Manuscript proof: `lem:gate`.
-/
theorem uniform_on_support_union {A M : Set V} {C : V → Prop}
    (hconn : NonedgeConnected G A)
    (hcontact : ∀ a ∈ A, HasContact G a M)
    (hstep : ∀ a ∈ A, ∀ b ∈ A, a≠b → ¬ G.Adj a b →
      ∀ u ∈ supportIn G M a, C u → ∀ v ∈ supportIn G M b, C v)
    (hnoniso : ∀ a ∈ A, ∃ b ∈ A, a≠b ∧ ¬ G.Adj a b) :
    ∀ u∈{m | m ∈ M ∧ HasContact G m A}, C u →
      ∀ v∈{m | m ∈ M ∧ HasContact G m A}, C v := by
  intro u hu hCu v hv
  obtain ⟨a,ha,hua⟩ := hu.2
  obtain ⟨b,hb,hne,hno⟩ := hnoniso a ha
  have hbC := hstep a ha b hb hne hno u ⟨hua.symm,hu.1⟩ hCu
  let S : Set V := {a | ∀ m ∈ supportIn G M a, C m}
  have hS : A ⊆ S := by
    apply hconn S ⟨b,hb,hbC⟩
    intro x hx y hy hne' hno'
    obtain ⟨w,hw,hxw⟩ := hcontact x hx.1
    exact hstep x hx.1 y hy hne' hno' w ⟨hxw,hw⟩ (hx.2 w ⟨hxw,hw⟩)
  obtain ⟨c,hc,hvc⟩ := hv.2
  exact hS hc v ⟨hvc.symm,hv.1⟩

end EvenHoleFreeGraphs
