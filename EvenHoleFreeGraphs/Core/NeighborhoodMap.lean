module

public import EvenHoleFreeGraphs.Core.Induced

/-! Local neighbourhood embeddings transfer two-clique covers. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u v
variable {V : Type u} {G : SimpleGraph V}

/-- Pull back a two-clique cover along an assignment of vertices.
Distinct vertices may share an image, provided the assignment has
clique fibres and reflects adjacency between distinct images.
No finiteness or EHF assumption is needed.

Manuscript proof: `lem:anchor`.
-/
theorem two_clique_cover_of_assignment {W : Type v}
    {J : SimpleGraph W} {D : Set V} {A B : Set W}
    (hA : J.IsClique A) (hB : J.IsClique B)
    (e : D → W) (hcover : ∀ x, e x ∈ A ∪ B)
    (hreflect : ∀ x y : D, x ≠ y →
      (e x = e y ∨ J.Adj (e x) (e y)) → G.Adj (x : V) (y : V)) :
    ∃ C E : Set V, G.IsClique C ∧ G.IsClique E ∧ D = C ∪ E := by
  classical
  let C (T : Set W) : Set V := {x | ∃ hx : x ∈ D, e ⟨x,hx⟩ ∈ T}
  have hcl (T : Set W) (hT : J.IsClique T) : G.IsClique (C T) := by
    intro x hx y hy hne
    obtain ⟨hx,hxT⟩ := hx
    obtain ⟨hy,hyT⟩ := hy
    apply hreflect ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hne (congrArg Subtype.val h))
    by_cases he : e ⟨x,hx⟩ = e ⟨y,hy⟩
    · exact Or.inl he
    · exact Or.inr (hT hxT hyT he)
  refine ⟨C A,C B,hcl A hA,hcl B hB,?_⟩
  ext x
  constructor
  · intro hx
    exact (hcover ⟨x,hx⟩).elim (fun h => Or.inl ⟨hx,h⟩)
      (fun h => Or.inr ⟨hx,h⟩)
  · rintro (⟨hx,_⟩|⟨hx,_⟩) <;> exact hx

/-- A local embedding of an open neighbourhood suffices to pull
back a two-clique cover. There is no need to embed the whole graph. -/
theorem bisimplicial_of_neighborhood_map {W : Type v}
    {J : SimpleGraph W} {m : V} {w : W}
    (hb : Bisimplicial J w)
    (e : G.neighborSet m → W) (hinj : Function.Injective e)
    (hsee : ∀ x, J.Adj w (e x))
    (hreflect : ∀ x y, J.Adj (e x) (e y) → G.Adj (x:V) (y:V)) :
    Bisimplicial G m := by
  obtain ⟨A,B,hA,hB,hcover⟩ := hb
  apply two_clique_cover_of_assignment hA hB e
  · intro x
    rw [← hcover]
    exact hsee x
  · intro x y hne h
    exact h.elim (fun he => False.elim (hne (hinj he))) (hreflect x y)

/-- In a completion or modified restriction, embed the retained
vertex set once. The only adjacency checks needed are at the witness
and between its original neighbours. Extra neighbours of its image
are harmless.

Manuscript proof: `lem:safe-join`.
-/
theorem bisimplicial_of_retained_embedding {W : Type v}
    {J : SimpleGraph W} {S : Set V} {m : S}
    (e : S → W) (hinj : Function.Injective e)
    (hb : Bisimplicial J (e m))
    (hfull : G.neighborSet (m : V) ⊆ S)
    (hsee : ∀ x : S, G.Adj (m : V) (x : V) → J.Adj (e m) (e x))
    (hreflect : ∀ x y : S, G.Adj (m : V) (x : V) →
      G.Adj (m : V) (y : V) → J.Adj (e x) (e y) → G.Adj (x : V) (y : V)) :
    Bisimplicial G (m : V) := by
  let f (x : G.neighborSet (m : V)) : W := e ⟨x,hfull x.property⟩
  apply bisimplicial_of_neighborhood_map hb f
  · intro x y h
    apply Subtype.ext
    exact congrArg (fun z : S => (z : V)) (hinj h)
  · intro x
    exact hsee ⟨x,hfull x.property⟩ x.property
  · intro x y h
    exact hreflect ⟨x,hfull x.property⟩ ⟨y,hfull y.property⟩
      x.property y.property h


end EvenHoleFreeGraphs
