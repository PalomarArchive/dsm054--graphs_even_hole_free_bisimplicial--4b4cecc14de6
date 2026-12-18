module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

/-! Largest- and smallest-cardinality members of nonempty finite families of sets.
Used to make extremal choices in the neutral-existence, universal-residual and
clique-cover arguments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {I X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] in
/-- Choose a member of largest cardinality in a nonempty finite family. -/
theorem exists_ncard_max_member {s : Finset I} (hs : s.Nonempty)
    (A : I → Set X) :
    ∃ i ∈ s, ∀ j ∈ s, (A j).ncard ≤ (A i).ncard := by
  exact Finset.exists_max_image s (fun i => (A i).ncard) hs

omit [Fintype X] in
/-- Choose a member of smallest cardinality in a nonempty finite
family. This is the minimum analogue of exists_ncard_max_member. -/
theorem exists_ncard_min_member {s : Finset I} (hs : s.Nonempty)
    (A : I → Set X) :
    ∃ i ∈ s, ∀ j ∈ s, (A i).ncard ≤ (A j).ncard := by
  exact Finset.exists_min_image s (fun i => (A i).ncard) hs

end EvenHoleFreeGraphs
