module

public import EvenHoleFreeGraphs.Connectors.BridgeTrace
public import EvenHoleFreeGraphs.Core.PathReversal
public import EvenHoleFreeGraphs.Connectors.ContactConvexity

/-! Necessary interval geometry for an even bridge.

Setting: P is an induced path, B an induced path s–t of even positive
length, and `BridgeCleanOn P B l r` holds on the range l..r ⊆ [0, L].
The closed contacts of s and of t on P, restricted to l..r, are index
intervals [as, bs] and [at, bt]. They are disjoint, and the two
inner extremes have opposite parity.

Case split on the position of the intervals:
* overlap: a common contact index contradicts the even bridge directly;
* bs < at: `mixed_contact_gap_odd` on [bs, at] with B;
* bt < as: the same lemma on the reversed bridge B.reverse, whose
  endpoints are t and s and whose interior is that of B. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- On a bounded range, the nonempty contact intervals of the endpoints
of a clean even bridge are disjoint, and the inner extremes have
opposite parity. No parity assumption on the outer extremes is needed.

Manuscript statement: `lem:even-bridge`.
-/
theorem InducedPath.even_bridge_interval_geometry {a b s t : V}
    (P : InducedPath G a b) (B : InducedPath G s t)
    (hG : EvenHoleFree G) (hp : 1 ≤ B.length) (heven : B.length % 2 = 0)
    {l r as bs at' bt : ℕ}
    (hclean : BridgeCleanOn P B l r)
    (hl : l ≤ as) (hab : as ≤ bs) (hbr : bs ≤ r)
    (hl' : l ≤ at') (hat : at' ≤ bt) (hbt : bt ≤ r)
    (hr : r ≤ P.length)
    (hsI : ∀ i, l ≤ i → i ≤ r → (P.closedContact s i ↔ as ≤ i ∧ i ≤ bs))
    (htI : ∀ i, l ≤ i → i ≤ r → (P.closedContact t i ↔ at' ≤ i ∧ i ≤ bt))
    : (bs < at' ∧ bs % 2 ≠ at' % 2) ∨
      (bt < as ∧ bt % 2 ≠ as % 2) := by
  have separated {v w : V} (Q : InducedPath G v w)
      (hpos : 1 ≤ Q.length) (hEven : Q.length % 2 = 0)
      (hQclean : BridgeCleanOn P Q l r)
      {av bv aw bw : ℕ}
      (hav : l ≤ av) (hbv : av ≤ bv) (hvw : bv < aw)
      (haw : aw ≤ bw) (hbw : bw ≤ r)
      (hv : ∀ k, l ≤ k → k ≤ r → (P.closedContact v k ↔ av ≤ k ∧ k ≤ bv))
      (hw : ∀ k, l ≤ k → k ≤ r → (P.closedContact w k ↔ aw ≤ k ∧ k ≤ bw))
      : bv % 2 ≠ aw % 2 := by
    have hv' : ∀ k, bv ≤ k → k ≤ aw → (P.closedContact v k ↔ k = bv) := by
      intro k hk hk'
      rw [hv k (by omega) (by omega)]
      omega
    have hw' : ∀ k, bv ≤ k → k ≤ aw → (P.closedContact w k ↔ k = aw) := by
      intro k hk hk'
      rw [hw k (by omega) (by omega)]
      omega
    have hcl : BridgeCleanOn P Q bv aw :=
      fun k hk hk' => hQclean k (by omega) (by omega)
    have h := P.mixed_contact_gap_odd Q hG hpos (by omega) (by omega) hcl hv' hw'
    omega
  by_cases hA : bs < at'
  · exact Or.inl ⟨hA,separated B hp heven hclean hl hab hA hat hbt hsI htI⟩
  by_cases hB : bt < as
  · have hcR : BridgeCleanOn P B.reverse l r := by
      intro k hk hk'
      obtain ⟨h1,h2⟩ := hclean k hk hk'
      refine ⟨by rw [B.reverse_interior]; exact h1,?_⟩
      intro hne1 hne2 z hz
      rw [B.reverse_interior] at hz
      exact h2 hne2 hne1 z hz
    exact Or.inr ⟨hB,separated B.reverse hp heven hcR hl' hat hB hab hbr htI hsI⟩
  -- Overlap: at' ≤ bs and as ≤ bt, so k = max as at' lies in both intervals.
  have hi : l ≤ max as at' := le_max_of_le_left hl
  have hir : max as at' ≤ r := by
    apply max_le <;> omega
  exact False.elim (P.even_bridge_no_shared_contact B hG hp heven hclean hi hir
    ((hsI _ hi hir).2 ⟨le_max_left _ _, by omega⟩)
    ((htI _ hi hir).2 ⟨le_max_right _ _, by omega⟩))

end EvenHoleFreeGraphs
