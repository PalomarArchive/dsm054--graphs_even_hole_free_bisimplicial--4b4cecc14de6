module

public import EvenHoleFreeGraphs.Core.PathIndex

/-! Generic reversal of induced paths, including singleton paths. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The same vertices traversed from `y` to `x`. -/
def InducedPath.reverse {x y : V} (p : InducedPath G x y) : InducedPath G y x where
  length := p.length
  vertices := ⟨fun i => p.vertices ⟨p.length-i.val,by omega⟩, by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg (fun k : Fin (p.length+1) => k.val) (p.vertices.injective h)
    change p.length-i.val = p.length-j.val at he
    exact Fin.ext (by omega)⟩
  first := by
    change p.vertices ⟨p.length-(0 : Fin (p.length+1)).val,_⟩ = y
    have he : (⟨p.length-(0 : Fin (p.length+1)).val,by omega⟩ :
        Fin (p.length+1)) = Fin.last p.length := by
      apply Fin.ext
      change p.length-(0 : Fin (p.length+1)).val = p.length
      rw [Fin.val_zero,Nat.sub_zero]
    rw [he]
    exact p.last
  last := by
    change p.vertices ⟨p.length-(Fin.last p.length).val,_⟩ = x
    have he : (⟨p.length-(Fin.last p.length).val,by omega⟩ :
        Fin (p.length+1)) = 0 := by
      apply Fin.ext
      change p.length-p.length = (0 : Fin (p.length+1)).val
      rw [Nat.sub_self,Fin.val_zero]
    rw [he]
    exact p.first
  adj_iff := by
    intro i j
    change G.Adj (p.vertices ⟨p.length-i.val,_⟩)
        (p.vertices ⟨p.length-j.val,_⟩) ↔ _
    rw [p.adj_iff]
    change (p.length-i.val+1=p.length-j.val ∨ p.length-j.val+1=p.length-i.val) ↔ _
    have hi := i.isLt
    have hj := j.isLt
    omega

omit [Fintype V] in
/-- Reversal preserves the support. -/
theorem InducedPath.reverse_support {x y : V} (p : InducedPath G x y) :
    p.reverse.support = p.support := by
  ext v
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨⟨p.length-i.val,by omega⟩,hi⟩
  · rintro ⟨i,hi⟩
    have hib := i.isLt
    let j : Fin (p.length+1) := ⟨p.length-i.val,by omega⟩
    refine ⟨j,?_⟩
    change p.vertices ⟨p.length-j.val,_⟩ = v
    have he : (⟨p.length-j.val,by omega⟩ : Fin (p.length+1)) = i := by
      apply Fin.ext
      change p.length-(p.length-i.val)=i.val
      omega
    rw [he]
    exact hi

omit [Fintype V] in
/-- Reversal reflects indices: `reverse.vertexAt t = vertexAt (length - t)`. -/
theorem InducedPath.reverse_vertexAt {x y : V} (p : InducedPath G x y)
    {t : ℕ} (ht : t ≤ p.length) :
    p.reverse.vertexAt t = p.vertexAt (p.length-t) := by
  change p.vertices ⟨p.length-min t p.length,_⟩ =
    p.vertices ⟨min (p.length-t) p.length,_⟩
  apply congrArg p.vertices
  apply Fin.ext
  change p.length-min t p.length = min (p.length-t) p.length
  rw [min_eq_left ht,min_eq_left (Nat.sub_le _ _)]

omit [Fintype V] in
/-- Reversing a path does not change its interior. -/
theorem InducedPath.reverse_interior {x y : V} (p : InducedPath G x y) :
    p.reverse.interior = p.interior := by
  have hL : p.reverse.length = p.length := rfl
  ext z
  constructor
  · rintro ⟨i, hi0, hil, rfl⟩
    -- Prove the index bounds with plain atoms, so omega does not see
    -- an unreduced `(⟨_, _⟩ : Fin _).val`.
    have hA : 0 < p.length - i.val := by omega
    have hB : p.length - i.val < p.length := by omega
    refine ⟨⟨p.length - i.val, by omega⟩, hA, hB, ?_⟩
    rfl
  · rintro ⟨j, hj0, hjl, rfl⟩
    have hA : 0 < p.length - j.val := by omega
    have hB : p.length - j.val < p.reverse.length := by omega
    refine ⟨⟨p.length - j.val, by omega⟩, hA, hB, ?_⟩
    have hj : (⟨p.length - (p.length - j.val), by omega⟩ : Fin (p.length + 1)) = j :=
      Fin.ext (by show p.length - (p.length - j.val) = j.val; omega)
    exact congrArg (⇑p.vertices) hj

end EvenHoleFreeGraphs
