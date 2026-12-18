module

public import EvenHoleFreeGraphs.Hole.LocalBoundaryParity
public import EvenHoleFreeGraphs.Core.ClosingPathParity

/-! Opposite exclusive boundary contacts are incompatible within a
single deeper component. The rim parity and the two-edge path
through f give incompatible closures of a connected exterior region. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A connected exterior region separated from the pivot cannot
meet both selected attachments. The rim route gives even parity,
whereas the two-edge route through f gives odd parity.

This is the same two-path parity certificate used in the private-pair
endpoint exclusion. It works with leaves in the region and needs
no path transfer to the completed graph.

Manuscript statement: `lem:separated-region`.
-/
theorem HatRim.separated_region_one_side {H T : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) {f y k : V}
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hfy : G.Adj f y) (hfk : G.Adj f k)
    (hT : CutConnected G T)
    (hTX : T ⊆ antineighborhood G H ∪ originalX G H)
    (hfT : f ∉ T) (hfmiss : ∀ v ∈ T, ¬ G.Adj f v)
    (hyT : HasContact G y T) (hkT : HasContact G k T) : False := by
  have hne : k ≠ y := fun he => originalY_not_K hy (he ▸ hk.1)
  have hno : ¬ G.Adj k y := R.largeClass_one_anticomplete hG k hk y hy
  obtain ⟨P,hPI⟩ := exists_inducedPath_through hT hkT hyT
  have hp := P.two_le_length hne hno
  have heven := R.exterior_large_hat_parity hG hk hy hno P (hPI.trans hTX)
  obtain ⟨B,hBL,hBI⟩ := exists_two_edge_path hfk.symm hfy hne hno
  have hd : Disjoint B.interior P.interior := by
    rw [hBI]
    apply Set.disjoint_left.mpr
    intro v hv hvP
    have he : v=f := hv
    exact hfT (he ▸ hPI hvP)
  have ha : Anticomplete G B.interior P.interior := by
    rw [hBI]
    intro v hv w hw
    have he : v=f := hv
    exact he.symm ▸ hfmiss w (hPI hw)
  have hpar := two_paths_opposite_parity hG B P (by omega) hp hd ha
  omega

end EvenHoleFreeGraphs
