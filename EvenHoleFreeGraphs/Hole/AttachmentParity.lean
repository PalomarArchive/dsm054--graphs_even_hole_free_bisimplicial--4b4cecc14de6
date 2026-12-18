module

public import EvenHoleFreeGraphs.Core.CycleIndex
public import EvenHoleFreeGraphs.Core.CyclicGeometry
public import EvenHoleFreeGraphs.Connectors.ConnectorParity
public import EvenHoleFreeGraphs.Core.PathParity
public import EvenHoleFreeGraphs.Core.LocalObstructions

/-! Leaf and hat geometry and the elementary parity of their rim closures. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A leaf at h, relative to H. -/
def LeafAt (G : SimpleGraph V) (H : Set V) (x h : V) : Prop :=
  x ∉ H ∧ h ∈ H ∧ ∀ t ∈ H, G.Adj x t ↔ t = h

omit [Fintype V] in
/-- Enumerate a hole starting at either endpoint of a specified hat base,
with the other endpoint at index one. -/
theorem exists_hat_indexing {H : Set V} {b : V} (hH : IsHole G H)
    (hhat : ∃ x ∈ H, ∃ y ∈ H, G.Adj x y ∧
      ∀ h ∈ H, G.Adj b h ↔ h = x ∨ h = y) :
    ∃ n : ℕ, 4 ≤ n ∧ ∃ f : Fin n ↪ V, Set.range f = H ∧
      (∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j) ∧
      ∀ i : Fin n, G.Adj b (f i) ↔ i.val < 2 := by
  obtain ⟨n, hn, f, hf, ha⟩ := hH
  obtain ⟨x, hx, y, hy, hxy, hb⟩ := hhat
  rw [← hf] at hx hy
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  obtain ⟨g,hg,hga,h0,h1⟩ := orient_hole_edge_exact hn f ha s t hxy
  have hr := hg.trans hf
  refine ⟨n,hn,g,hr,hga,?_⟩
  intro i
  have hm : g i ∈ H := by rw [← hr]; exact ⟨i,rfl⟩
  rw [hb _ hm, ← h0, ← h1]
  constructor
  · rintro (he | he)
    · have hi := congrArg Fin.val (g.injective he)
      change i.val=0 at hi
      omega
    · have hi := congrArg Fin.val (g.injective he)
      change i.val=1 at hi
      omega
  · intro hi
    by_cases hz : i.val=0
    · exact Or.inl (congrArg g (Fin.ext hz))
    · exact Or.inr (congrArg g (Fin.ext (by change i.val = 1; omega)))

end EvenHoleFreeGraphs
