module

public import EvenHoleFreeGraphs.Core.PathOperations

/-! Lift paths from induced restrictions, retaining exact interior data. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- An induced path in a restriction is an induced path in the
original graph, with exactly the image of its interior. -/
def InducedPath.liftInduced {S : Set V} {x y : S}
    (P : InducedPath (G.induce S) x y) : InducedPath G (x : V) (y : V) where
  length := P.length
  vertices := P.vertices.trans ⟨Subtype.val,Subtype.val_injective⟩
  first := congrArg Subtype.val P.first
  last := congrArg Subtype.val P.last
  adj_iff := P.adj_iff

omit [Fintype V] in
/-- The interior of the lifted path is the image of the interior of the restricted path. -/
theorem InducedPath.liftInduced_interior {S : Set V} {x y : S}
    (P : InducedPath (G.induce S) x y) :
    P.liftInduced.interior = Subtype.val '' P.interior := by
  ext z
  constructor
  · rintro ⟨i,hi,hj,he⟩
    exact ⟨P.vertices i,⟨i,hi,hj,rfl⟩,he⟩
  · rintro ⟨w,⟨i,hi,hj,he⟩,hw⟩
    exact ⟨i,hi,hj,(congrArg Subtype.val he).trans hw⟩

omit [Fintype V] in
/-- If the interior of the restricted path lies in the preimage of `B`, the lifted interior lies in `B`. -/
theorem InducedPath.liftInduced_subset {S B : Set V} {x y : S}
    (P : InducedPath (G.induce S) x y)
    (h : P.interior⊆Subtype.val ⁻¹' B) : P.liftInduced.interior⊆B := by
  intro t ht
  rw [P.liftInduced_interior] at ht
  obtain ⟨z,hz,rfl⟩ := ht
  exact h hz

end EvenHoleFreeGraphs
