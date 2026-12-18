module

public import EvenHoleFreeGraphs.Induction.Finish

/-!
# Principal protection theorems

The exact inductive statement of the 2008 Theorem 3.1 is a direct
consequence of the simultaneous protected-hole and protected-clique
proof. The latter also establishes both assertions of Theorem 1.2
unconditionally.
-/

public section

namespace EvenHoleFreeGraphs

universe u

/-- Addario-Berry–Chudnovsky–Havet–Reed–Seymour (2008), Theorem 3.1.
The hypothesis is Theorem 1.2 itself, on strictly smaller graphs,
not the desired conclusion for the present graph.

Manuscript statement: `thm:hole-induction`.
-/
theorem hole_protection_induction {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (H : Set V) (hH : IsHole G H)
    (hnd : (antineighborhood G H).Nonempty) :
    ∃ v ∈ antineighborhood G H, Bisimplicial G v :=
  hole_protection_of_smaller G hG hsmall H hH hnd

/-- The protected-hole assertion of the 2008 Theorem 1.2,
without a smaller-order hypothesis. -/
theorem hole_protection {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : EvenHoleFree G) (H : Set V) (hH : IsHole G H)
    (hnd : (antineighborhood G H).Nonempty) :
    ∃ v ∈ antineighborhood G H, Bisimplicial G v :=
  (simultaneous_protection G hG).1 H hH hnd

/-- The protected-clique assertion of the 2008 Theorem 1.2,
without a smaller-order hypothesis. The clique may have size 0, 1 or 2. -/
theorem clique_protection {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : EvenHoleFree G) (Q : Set V) (hQ : G.IsClique Q)
    (hcard : Q.ncard ≤ 2) (hnd : (antineighborhood G Q).Nonempty) :
    ∃ v ∈ antineighborhood G Q, Bisimplicial G v :=
  (simultaneous_protection G hG).2 Q hQ hcard hnd

end EvenHoleFreeGraphs
