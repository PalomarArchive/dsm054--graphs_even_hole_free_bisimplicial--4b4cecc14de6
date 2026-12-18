module

public import EvenHoleFreeGraphs.Edge.BoundaryData

/-! Common boundary attachments and the external closing paths
used in the first marker parity test. The same parity calculation
forces uniform incidence on A₀ before ruling out the complete case. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A gate vertex has no neighbour in the nonuniversal family. -/
theorem gate_misses_nonuniversal {x y k a : V}
    (hk : k ∈ edgeGateSet G x y)
    (ha : a ∈ edgeNonuniversal G x y) : ¬ G.Adj k a := by
  intro h
  exact hk.1.2 ⟨hk.1.1,a,ha,h⟩

omit [Fintype V] in
/-- The three possible internal vertices of the external closing
path have no contact with the allowed interior of the boundary
connector. -/
theorem EdgeBoundaryData.closure_interior_misses {x y b a u : V} {T : Set V}
    (F : EdgeBoundaryData G x y T b)
    (hG : EvenHoleFree G) (hxy : G.Adj x y)
    (ha : a ∈ edgeNonuniversal G x y)
    (hu : u ∈ supportIn G (edgeResidual G x y) a)
    {z : V} (hz : z ∈ T ∪ edgeOppositeMinus G x y) :
    ¬ G.Adj z u ∧ ¬ G.Adj z a ∧ ¬ G.Adj z x := by
  have huU := edgeSupport_subset_union ha hu
  rcases hz with ht|hp
  · have hzM := F.residual ht
    exact ⟨fun h => F.unionAnticomplete u huU z ht h.symm,
      fun h => Set.disjoint_left.mp F.unionDisjoint ⟨hzM,a,ha,h⟩ ht,
      (edgeResidual_data hzM).2.2.1⟩
  · exact ⟨hp.2 u huU,fun h =>
      edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) hxy a ha.1 z hp.1 h.symm,
      hp.1.2.2⟩

/-- If c sees all nonuniversal attachments then it sees every
root as well, by the square on any fixed nonadjacent pair. -/
theorem common_complete_nonuniversal_implies_left {x y c : V}
    (hG : EvenHoleFree G) (hA : ¬ G.IsClique (edgeLeft G x y))
    (hc : c ∈ edgeCommon G x y)
    (hca : ∀ a ∈ edgeNonuniversal G x y, G.Adj c a) :
    ∀ a ∈ edgeLeft G x y, G.Adj c a := by
  classical
  intro r hr
  by_cases hr₀ : r ∈ edgeNonuniversal G x y
  · exact hca r hr₀
  obtain ⟨a,ha,a',ha',hne,hno⟩ := edgeNonuniversal_pair hA
  have hcr : c≠r := fun he => hr.2.2 (he ▸ hc.2.2)
  have har := root_adj_family (show r ∈ edgeRoots G x y from ⟨hr,hr₀⟩) ha.1
    (fun he => hr₀ (he.symm ▸ ha))
  have ha'r := root_adj_family (show r ∈ edgeRoots G x y from ⟨hr,hr₀⟩) ha'.1
    (fun he => hr₀ (he.symm ▸ ha'))
  by_contra hmiss
  exact squareFree_of_evenHoleFree hG c a r a' hcr hne
    (hca a ha) har.symm ha'r (hca a' ha').symm hmiss hno

end EvenHoleFreeGraphs
