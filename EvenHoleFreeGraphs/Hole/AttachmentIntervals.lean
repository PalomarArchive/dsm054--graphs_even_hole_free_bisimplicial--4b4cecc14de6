module

public import EvenHoleFreeGraphs.Hole.Classification
public import EvenHoleFreeGraphs.Hole.CounterexampleReductions
public import EvenHoleFreeGraphs.Core.ResidualComponents
public import EvenHoleFreeGraphs.Core.CyclicGeometry

/-! Shared elementary geometry for ABCHRS (Addario-Berry, Chudnovsky, Havet, Reed, Seymour, 2008) 3.1(2),(3).
Use separated connected intervals of a hole, not explicit theta
configurations. The third connected set is the antineighbourhood. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A nonclone large attachment has at least three contacts. -/
theorem originalB_card {H : Set V} {b : V}
    (hb : b ∈ originalB G H) : 3 ≤ (supportIn G H b).ncard :=
  originalK_card hb.1

/-- Nonclone large attachments are attachments of `H`. -/
theorem originalB_attachment {H : Set V} {b : V}
    (hb : b ∈ originalB G H) : b ∈ attachments G H :=
  originalK_attachment hb.1

/-- A nonclone large attachment cannot have its entire trace in
a two-edge rim path. Cardinality would force equality and hence
make the attachment a clone. -/
theorem originalB_not_path_triple {H : Set V} {b x y z : V}
    (hH : IsHole G H) (hb : b ∈ originalB G H) (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hxz : x ≠ z) :
    ¬ supportIn G H b ⊆ ({x,y,z} : Set V) := by
  classical
  intro hsub
  have hT : ({x,y,z} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨x,y,z,hxy.ne,hxz,hyz.ne,rfl⟩
  have he : supportIn G H b = ({x,y,z} : Set V) :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hT]; exact originalB_card hb)
  have hx : x ∈ supportIn G H b := by rw [he]; simp
  have hy : y ∈ supportIn G H b := by rw [he]; simp
  have hz : z ∈ supportIn G H b := by rw [he]; simp
  have hn : ¬ G.Adj x z := fun h =>
    hole_no_triangle hH hx.2 hy.2 hz.2 hxy hyz h.symm
  apply hb.2
  refine ⟨y,hb.1.1,hy.2,x,hx.2,z,hz.2,hxz,hxy,hyz,hn,?_⟩
  intro w hw
  have hmem : G.Adj b w ↔ w ∈ supportIn G H b :=
    ⟨fun h => ⟨h,hw⟩,fun h => h.1⟩
  rw [he] at hmem
  exact hmem

/-- A nonadjacent effective attachment pair cannot contact two
disjoint anticomplete connected subsets of the hole. -/
theorem attachment_two_sets_impossible {H S T : Set V} {x y : V}
    (hG : EvenHoleFree G) (hM : CutConnected G (antineighborhood G H))
    (heff : EffectiveAttachments G H)
    (hx : x ∈ attachments G H) (hy : y ∈ attachments G H)
    (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hS : S ⊆ H) (hT : T ⊆ H)
    (hSc : CutConnected G S) (hTc : CutConnected G T)
    (hd : Disjoint S T) (ha : Anticomplete G S T)
    (hxS : HasContact G x S) (hyS : HasContact G y S)
    (hxT : HasContact G x T) (hyT : HasContact G y T) : False := by
  exact three_connected_sets_impossible hG hne hn hSc hTc hM hd
    (Set.disjoint_left.mpr fun _ hs hm => hm.1 (hS hs))
    (Set.disjoint_left.mpr fun _ ht hm => hm.1 (hT ht))
    ha (fun s hs m hm h => hm.2 s (hS hs) h.symm)
    (fun t ht m hm h => hm.2 t (hT ht) h.symm)
    hxS hyS hxT hyT (heff x hx) (heff y hy)

end EvenHoleFreeGraphs
