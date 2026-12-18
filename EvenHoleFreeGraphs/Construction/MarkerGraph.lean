module

public import EvenHoleFreeGraphs.Core.ConstructionPaths

/-! Adjoining markers to a graph. The marker graph and each
marker neighbourhood are parameters; incidences of the base vertices never change. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u v
variable {X : Type u} {B : Type v}

/-- Adjoin an arbitrary graph of markers with specified base neighbours. -/
def markerGraph (E : SimpleGraph X) (K : SimpleGraph B)
    (N : B → Set X) : SimpleGraph (X ⊕ B) where
  Adj x y := match x,y with
    | .inl x,.inl y => E.Adj x y
    | .inl x,.inr b => x ∈ N b
    | .inr b,.inl x => x ∈ N b
    | .inr b,.inr c => K.Adj b c
  symm := ⟨by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    rcases x with x|x
    · exact E.irrefl h
    · exact K.irrefl h⟩

/-- A hole avoiding all markers is already a hole of the base graph. -/
theorem markerGraph_old_hole_impossible [Fintype X] [Fintype B]
    {E : SimpleGraph X} {K : SimpleGraph B} {N : B → Set X}
    (hE : EvenHoleFree E) {k : ℕ} (hk : 2 ≤ k)
    (f : Fin (2*k) ↪ X ⊕ B)
    (ha : ∀ i j, (markerGraph E K N).Adj (f i) (f j) ↔
      (SimpleGraph.cycleGraph (2*k)).Adj i j)
    (hold : ∀ i, ∃ x : X, f i = .inl x) : False := by
  classical
  let g (i : Fin (2*k)) := (hold i).choose
  have hg (i : Fin (2*k)) : f i = .inl (g i) := (hold i).choose_spec
  let e : Fin (2*k) ↪ X := ⟨g,by
    intro i j he
    apply f.injective
    rw [hg i,hg j,he]⟩
  apply hE k hk (Set.range e)
  refine ⟨by omega,e,rfl,?_⟩
  intro i j
  have h := ha i j
  rw [hg i,hg j] at h
  exact h

/-- A vertex outside the marker interface is a base vertex. -/
theorem markerGraph_exterior_old (z : X ⊕ B)
    (hz : z ∉ Set.range (Sum.inr : B → X ⊕ B)) :
    ∃ x : X, z = Sum.inl x := by
  cases z with
  | inl x => exact ⟨x,rfl⟩
  | inr b => exact False.elim (hz ⟨b,rfl⟩)

/-- The graph outside the marker interface is even-hole-free
whenever the base graph is. -/
theorem markerGraph_exterior_evenHoleFree [Fintype X] [Fintype B]
    {E : SimpleGraph X} {K : SimpleGraph B} {N : B → Set X}
    (hE : EvenHoleFree E) :
    EvenHoleFree ((markerGraph E K N).induce (Set.range (Sum.inr : B → X ⊕ B))ᶜ) := by
  classical
  intro k hk H hH
  obtain ⟨_,f,_,ha⟩ := hH
  let g : Fin (2*k) ↪ (X ⊕ B) := f.trans ⟨Subtype.val,Subtype.val_injective⟩
  exact markerGraph_old_hole_impossible hE hk g ha
    (fun i => markerGraph_exterior_old (f i).val (f i).property)

/-- Project a path avoiding all markers to the base graph. No
default base vertex is required: every indexed vertex has a base
preimage. This is independent of the marker graph. -/
theorem markerGraph_exterior_path [Fintype B] {E : SimpleGraph X}
    {K : SimpleGraph B} {N : B → Set X} {a b : X}
    (P : InducedPath (markerGraph E K N) (Sum.inl a) (Sum.inl b))
    (hold : ∀ z ∈ P.support, ∃ x : X, z = Sum.inl x) :
    ∃ Q : InducedPath E a b, Q.length = P.length ∧
      (∀ z ∈ Q.support, Sum.inl z ∈ P.support) ∧
      (∀ z ∈ Q.interior, Sum.inl z ∈ P.interior) := by
  classical
  have hex (i : Fin (P.length+1)) : ∃ x : X, P.vertices i = Sum.inl x :=
    hold _ ⟨i,rfl⟩
  let f (i : Fin (P.length+1)) : X := (hex i).choose
  have hf (i : Fin (P.length+1)) : P.vertices i = Sum.inl (f i) :=
    (hex i).choose_spec
  let Q : InducedPath E a b := {
    length := P.length
    vertices := ⟨f,by
      intro i j h
      apply P.vertices.injective
      rw [hf i,hf j,h]⟩
    first := by
      apply Sum.inl.inj (β:=B)
      exact (hf 0).symm.trans P.first
    last := by
      apply Sum.inl.inj (β:=B)
      exact (hf (Fin.last P.length)).symm.trans P.last
    adj_iff := by
      intro i j
      have h := P.adj_iff i j
      rw [hf i,hf j] at h
      exact h
  }
  refine ⟨Q,rfl,?_,?_⟩
  · rintro z ⟨i,he⟩
    exact ⟨i,(hf i).trans (congrArg Sum.inl he)⟩
  · rintro z ⟨i,hi,hj,he⟩
    exact ⟨i,hi,hj,(hf i).trans (congrArg Sum.inl he)⟩

/-- Adjacent markers have a common two-element marker graph. -/
def twoMarkerGraph (E : SimpleGraph X) (N : Bool → Set X) :
    SimpleGraph (X ⊕ Bool) :=
  markerGraph E ⊤ N

/-- One marker, with an arbitrary neighbourhood. -/
def oneMarkerGraph (E : SimpleGraph X) (N : Set X) :
    SimpleGraph (X ⊕ Unit) :=
  markerGraph E ⊥ (fun _ => N)

end EvenHoleFreeGraphs
