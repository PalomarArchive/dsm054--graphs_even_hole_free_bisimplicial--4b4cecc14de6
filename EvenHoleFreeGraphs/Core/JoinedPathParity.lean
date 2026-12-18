module

public import EvenHoleFreeGraphs.Core.JoinedPathCertificate
public import EvenHoleFreeGraphs.Core.Holes

/-! Parity of two induced paths joined by matching endpoint edges. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The parity of two induced paths joined by exactly two matching
endpoint edges. A triangle (one edge and a singleton) is allowed. -/
theorem joined_paths_odd (hG : EvenHoleFree G) {x y : V}
    (p : InducedPath G x y) (hp : 1 ≤ p.length)
    (w : ℕ → V) (d : ℕ)
    (hwinj : ∀ i ≤ d, ∀ j ≤ d, w i = w j → i = j)
    (hwadj : ∀ i ≤ d, ∀ j ≤ d,
      G.Adj (w i) (w j) ↔ i+1=j ∨ j+1=i)
    (hdis : ∀ i ≤ p.length, ∀ j ≤ d, p.vertexAt i ≠ w j)
    (hcross : ∀ i ≤ p.length, ∀ j ≤ d,
      G.Adj (p.vertexAt i) (w j) ↔
        (i=0 ∧ j=0) ∨ (i=p.length ∧ j=d)) :
    (p.length+d+2)%2 = 1 := by
  by_cases hN : 4 ≤ p.length+d+2
  · exact hole_length_mod_two hG (joined_paths_hole p hp w d hwinj hwadj hdis hcross hN)
  · omega

end EvenHoleFreeGraphs
