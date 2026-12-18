module

public import EvenHoleFreeGraphs.Hole.AttachmentIntervals
public import EvenHoleFreeGraphs.Core.CyclicGeometry

/-! Closed cyclic arcs with indices 0 through n (n repeats zero).
This makes both orientations of the separated-interval arguments
available without duplicating reflection proofs. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The reusable form of the theta argument for two cyclic arcs:
each arc contains a contact of each attachment. -/
theorem attachment_arcs_impossible {H : Set V} {x y : V}
    (hG : EvenHoleFree G) (hM : CutConnected G (antineighborhood G H))
    (heff : EffectiveAttachments G H)
    (hx : x ∈ attachments G H) (hy : y ∈ attachments G H)
    (hne : x ≠ y) (hno : ¬ G.Adj x y)
    {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f = H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r p q : ℕ} (hlr : l ≤ r) (hpq : p ≤ q)
    (hgap : r+2 ≤ p) (hwrap : q+2 ≤ n+l) (hq : q ≤ n)
    (hxS : HasContact G x (holeArc (by omega : 0<n) f l r))
    (hyS : HasContact G y (holeArc (by omega : 0<n) f l r))
    (hxT : HasContact G x (holeArc (by omega : 0<n) f p q))
    (hyT : HasContact G y (holeArc (by omega : 0<n) f p q)) : False := by
  obtain ⟨hd,han⟩ := holeArcs_separated hn f ha hgap hwrap hq
  exact attachment_two_sets_impossible hG hM heff hx hy hne hno
    (holeArc_subset _ f hf _ _) (holeArc_subset _ f hf _ _)
    (holeArc_connected hn f ha hlr (by omega)) (holeArc_connected hn f ha hpq hq)
    hd han hxS hyS hxT hyT

end EvenHoleFreeGraphs
