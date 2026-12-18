module

public import EvenHoleFreeGraphs.Edge.OrientedAbsorption

/-! Disjointness of the supports of nonadjacent common attachments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Common nonedges have disjoint supports even before any
orientation or interval argument. -/
theorem common_nonedge_disjoint {x y c e : V}
    (hG : SquareFree G) (hc : c ∈ edgeCommon G x y) (he : e ∈ edgeCommon G x y)
    (hne : c≠e) (hno : ¬ G.Adj c e) :
    Disjoint (supportIn G (edgeResidual G x y) c)
      (supportIn G (edgeResidual G x y) e) := by
  apply Set.disjoint_left.mpr
  intro m hm ht
  exact hno (shared_protector_adj hG hm.2 (Or.inl rfl : x ∈ ({x,y} : Set V))
    hne hc.2.1 he.2.1 hm.1 ht.1)

end EvenHoleFreeGraphs
