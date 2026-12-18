module

public import EvenHoleFreeGraphs.Connectors.ContactRigidity
public import EvenHoleFreeGraphs.Core.SixHole

/-! The fixed-tail switch, including the length-two case.
The joint shortest-path condition is over the entire attachment family,
not merely the starting attachment. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Hypotheses of the fixed-tail switch: attachments `A` outside `M`, a reference
vertex `d`, and a protector `h`, with the connector rule of parity `ε`. -/
structure FixedTailContext (G : SimpleGraph V) (A M : Set V)
    (d h : V) (ε : ℕ) : Prop where
  outside : ∀ a ∈ A, a ∉ M
  refOutside : d ∉ M
  refDistinct : ∀ a ∈ A, a ≠ d
  refMisses : ∀ a ∈ A, ¬ G.Adj a d
  protectorOutside : h ∉ M
  protectorDistinct : h ≠ d
  protectorSees : ∀ a ∈ A, G.Adj a h
  protectorMisses : ∀ m ∈ M, ¬ G.Adj h m
  protectorMissesRef : ¬ G.Adj h d
  rule : ConnectorRule G A M d ε

omit [Fintype V] in
/-- Nonadjacent attachments sharing a protector have disjoint supports. -/
theorem FixedTailContext.nonedge_support_disjoint {A M : Set V}
    {d h a b : V} {ε : ℕ} (H : FixedTailContext G A M d h ε)
    (hG : SquareFree G) (ha : a ∈ A) (hb : b ∈ A)
    (hne : a ≠ b) (hno : ¬ G.Adj a b) :
    Disjoint (supportIn G M a) (supportIn G M b) := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  exact hG a h b w hne
    (fun he => H.protectorOutside (he.symm ▸ hw.2))
    (H.protectorSees a ha) (H.protectorSees b hb).symm
    hw'.1 hw.1.symm hno (H.protectorMisses w hw.2)

/-- `A` is connected in the nonadjacency graph: every subset of `A` closed under
nonadjacency that meets `A` contains all of `A`. -/
def NonedgeConnected (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ R : Set V, (A ∩ R).Nonempty →
    (∀ a ∈ A ∩ R, ∀ b ∈ A, a ≠ b → ¬ G.Adj a b → b ∈ R) →
    A ⊆ R


/-- Choose a joint-shortest connector, minimizing over the whole
starting family and all paths in the allowed residual region. -/
theorem exists_joint_shortest_connector {A E : Set V} {d : V}
    (hex : ∃ a ∈ A, ∃ P : InducedPath G a d, P.interior ⊆ E) :
    ∃ a ∈ A, ∃ P : InducedPath G a d, P.interior ⊆ E ∧
      ∀ b ∈ A, ∀ Q : InducedPath G b d, Q.interior ⊆ E →
        P.length ≤ Q.length := by
  classical
  let T (n : ℕ) : Prop :=
    ∃ a ∈ A, ∃ P : InducedPath G a d, P.interior ⊆ E ∧ P.length = n
  obtain ⟨a,ha,P,hPE⟩ := hex
  have hex' : ∃ n, T n := ⟨P.length,a,ha,P,hPE,rfl⟩
  obtain ⟨b,hb,Q,hQE,hQL⟩ := Nat.find_spec hex'
  refine ⟨b,hb,Q,hQE,?_⟩
  intro c hc R hRE
  rw [hQL]
  exact Nat.find_min' hex' (show T R.length from ⟨c,hc,R,hRE,rfl⟩)

omit [Fintype V] in
/-- Restricting the starting family preserves all fixed-tail hypotheses. -/
theorem FixedTailContext.restrict {A B M : Set V} {d h : V} {ε : ℕ}
    (H : FixedTailContext G A M d h ε) (hBA : B ⊆ A) :
    FixedTailContext G B M d h ε := by
  exact {
    outside := fun a ha => H.outside a (hBA ha)
    refOutside := H.refOutside
    refDistinct := fun a ha => H.refDistinct a (hBA ha)
    refMisses := fun a ha => H.refMisses a (hBA ha)
    protectorOutside := H.protectorOutside
    protectorDistinct := H.protectorDistinct
    protectorSees := fun a ha => H.protectorSees a (hBA ha)
    protectorMisses := H.protectorMisses
    protectorMissesRef := H.protectorMissesRef
    rule := fun a ha => H.rule a (hBA ha)
  }

end EvenHoleFreeGraphs
