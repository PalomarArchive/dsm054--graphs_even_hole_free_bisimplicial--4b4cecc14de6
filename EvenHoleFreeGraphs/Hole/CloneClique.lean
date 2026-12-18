module

public import EvenHoleFreeGraphs.Hole.ConnectorSwitch

/-! The clone-clique conclusion, derived from the local hat connector lemma.
No further exclusion is required. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A pair of nonadjacent clones cannot have equal bases: their
two outer contacts together with the clones form an induced square. -/
theorem clones_adjacent_same_base {H : Set V} {c d a : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hc : CloneAt G H c a) (hd : CloneAt G H d a)
    (hne : c ≠ d) : G.Adj c d := by
  by_contra hn
  obtain ⟨_,_,x,hx,y,hy,hxy,hxa,hay,hnxy,hcontact⟩ := hc
  have hcx := (hcontact x hx).2 (Or.inl rfl)
  have hcy := (hcontact y hy).2 (Or.inr (Or.inr rfl))
  have hdx := hd.sees_base_and_neighbors hH hx (Or.inr hxa.symm)
  have hdy := hd.sees_base_and_neighbors hH hy (Or.inr hay)
  exact squareFree_of_evenHoleFree hG c x d y hne hxy
    hcx hdx.symm hdy hcy.symm hn hnxy

omit [Fintype V] in
/-- Every clone is an attachment. -/
theorem CloneAt.attachment {H : Set V} {c a : V}
    (hc : CloneAt G H c a) (hH : IsHole G H) : c ∈ attachments G H :=
  ⟨hc.1,a,hc.2.1,hc.sees_base_and_neighbors hH hc.2.1 (Or.inl rfl)⟩

end EvenHoleFreeGraphs
