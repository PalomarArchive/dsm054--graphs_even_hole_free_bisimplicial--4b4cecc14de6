module

public import EvenHoleFreeGraphs.Induction.LocalProtection

/-! Replacement-hole protection. A replacement hole is obtained by strict induced
restriction, so no completion of the graph is needed. The main result,
`replacement_hole_dominates`, says that a replacement hole cannot leave an
antineighbour of the hole exposed when its retained vertices dominate all
original attachments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A replacement hole in a proper restriction containing Hᶜ
cannot leave an antineighbour of the hole exposed if its retained
hole vertices dominate all original attachments. No completion
or adjacency modification is involved. -/
theorem replacement_hole_dominates {H A T : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (_hA : A ⊆ H) (hproper : ∃ v ∈ H, v ∉ A)
    (hT : IsHole G T) (hAT : A ⊆ T) (hTS : T ⊆ Hᶜ ∪ A)
    (hcover : ∀ v ∈ attachments G H, HasContact G v A) :
    Disjoint (antineighborhood G H) (antineighborhood G T) := by
  apply Set.disjoint_left.mpr
  intro m hm hmT
  apply no_safe_protecting_set hG hsmall (Or.inl hT) hbad _ _ ⟨m,hm,hmT⟩
  · obtain ⟨w,hwH,hwA⟩ := hproper
    exact ⟨w,hwH,fun hw => (hTS hw).elim (fun h => h hwH) hwA⟩
  · intro v hv h
    obtain ⟨a,ha,hva⟩ := hcover v hv
    exact h.2 a (hAT ha) hva

end EvenHoleFreeGraphs
