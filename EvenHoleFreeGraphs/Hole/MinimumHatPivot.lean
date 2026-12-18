module

public import EvenHoleFreeGraphs.Hole.HatReference
public import EvenHoleFreeGraphs.Hole.AttachmentPair
public import EvenHoleFreeGraphs.Induction.Descent

/-! Minimal-hat good vertices. Goodness survives closed-neighbourhood
descent; minimize hat support first and closed neighbourhood second. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Every nonempty family has a member with minimal cardinality of
its closed neighbourhood. Strict inclusion is therefore impossible. -/
theorem exists_minimal_closed_neighborhood {F : Set V} (hF : F.Nonempty) :
    ∃ f ∈ F, ∀ w ∈ F, ¬ closedNeighborhood G w ⊂ closedNeighborhood G f := by
  classical
  let P (n : ℕ) := ∃ f ∈ F, (closedNeighborhood G f).ncard=n
  have hex : ∃ n, P n := by
    obtain ⟨f,hf⟩ := hF
    exact ⟨_,f,hf,rfl⟩
  obtain ⟨f,hf,he⟩ := Nat.find_spec hex
  refine ⟨f,hf,?_⟩
  intro w hw hsub
  have hlt := Set.ncard_lt_ncard hsub
  have hmin := Nat.find_min' hex (show P (closedNeighborhood G w).ncard from ⟨w,hw,rfl⟩)
  omega

/-- Edges incident to residual vertices are unchanged in the
completion; the new markers are not neighbours of those vertices. -/
theorem HatRim.completed_residual_adj {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {m : V} (hm : m ∈ antineighborhood G H)
    (x : (Hᶜ : Set V)) :
    (R.completedGraph hG D).Adj (Sum.inl ⟨m,hm.1⟩) (Sum.inl x) ↔ G.Adj m (x:V) := by
  exact R.completed_plain_adj hG D ⟨m,hm.1⟩ x
    (fun h => Set.disjoint_left.mp originalY_disjoint hm h)
    (fun h => Set.disjoint_left.mp originalK_disjoint hm h.1)

/-- Closed-neighbourhood containment between residual vertices
survives the completion.

Manuscript proof: `thm:hole-induction`.
-/
theorem HatRim.completed_closed_subset {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {w m : V}
    (hw : w ∈ antineighborhood G H) (hm : m ∈ antineighborhood G H)
    (hsub : closedNeighborhood G w ⊆ closedNeighborhood G m) :
    closedNeighborhood (R.completedGraph hG D) (Sum.inl ⟨w,hw.1⟩) ⊆
      closedNeighborhood (R.completedGraph hG D) (Sum.inl ⟨m,hm.1⟩) := by
  intro z hz
  rcases z with x|b
  · have h : (x:V) ∈ closedNeighborhood G w := by
      rcases hz with he|ha
      · exact Or.inl (congrArg Subtype.val (Sum.inl.inj he))
      · exact Or.inr ((R.completed_residual_adj hG D hw x).1 ha)
    rcases hsub h with he|ha
    · exact Or.inl (congrArg Sum.inl (Subtype.ext he))
    · exact Or.inr ((R.completed_residual_adj hG D hm x).2 ha)
  · rcases hz with he|ha
    · cases he
    · have hres := (R.completed_residual_old_iff hG D ⟨w,hw.1⟩).2 hw
      have hb : Sum.inr b ∈ completedMarkerPair Hᶜ := by
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact False.elim (hres.2 _ hb ha)

/-- A strict original closed-neighbourhood descent of a good
residual vertex remains in the good family. -/
theorem HatRim.goodFamily_of_closed_subset {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {w m : V} (hm : m ∈ R.goodFamily hG D)
    (hne : w≠m) (hsub : closedNeighborhood G w ⊆ closedNeighborhood G m) :
    w ∈ R.goodFamily hG D := by
  obtain ⟨hm,hgood⟩ := hm
  have hw := residual_of_closed_subset hm hsub
  refine ⟨hw,bisimplicial_of_closed_subset ?_ (R.completed_closed_subset hG D hw hm hsub) hgood⟩
  intro he
  exact hne (congrArg Subtype.val (Sum.inl.inj he))

/-- The desired critical pivot: good in the completed graph,
with an original claw involving a hat, a K⁻ vertex and a residual
vertex, and with minimum hat support cardinality among good vertices. -/
structure CriticalHatPivot (G : SimpleGraph V) {H : Set V} (R : HatRim G H)
    (F : Set V) (f y k b : V) : Prop where
  good : f ∈ F
  hat : y ∈ originalY G H
  large : k ∈ R.largeClass 1
  residual : b ∈ antineighborhood G H
  claw : ClawAt G f y k b
  minHats : ∀ m ∈ F,
    (supportIn G (originalY G H) f).ncard ≤ (supportIn G (originalY G H) m).ncard

/-- A good residual vertex's original claw must include a newly
joined pair. A third attachment leaf would have to be a hat by
its independence from the large leaf, contradicting hat incompatibility.

Manuscript proof: `thm:hole-induction`.
-/
theorem HatRim.claw_of_goodFamily {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {f : V} (hf : f ∈ R.goodFamily hG D)
    (hclaw : ∃ a b c, ClawAt G f a b c) :
    ∃ y ∈ originalY G H, ∃ k ∈ R.largeClass 1,
      ∃ b ∈ antineighborhood G H, ClawAt G f y k b := by
  classical
  obtain ⟨hm,hgood⟩ := hf
  let New (a b : V) : Prop :=
    (a ∈ originalY G H ∧ b ∈ R.largeClass 1) ∨
    (a ∈ R.largeClass 1 ∧ b ∈ originalY G H)
  have swap {a b c : V} (h : ClawAt G f a b c) : ClawAt G f b a c :=
    ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,
      fun ha => h.2.2.2.2.2.2.1 ha.symm,h.2.2.2.2.2.2.2.2,h.2.2.2.2.2.2.2.1⟩
  have finish {a b c : V} (hc : ClawAt G f a b c)
      (ha : a ∈ originalY G H) (hb : b ∈ R.largeClass 1) :
      ∃ y ∈ originalY G H, ∃ k ∈ R.largeClass 1,
        ∃ w ∈ antineighborhood G H, ClawAt G f y k w := by
    have hcM : c ∈ antineighborhood G H := by
      by_contra hno
      obtain ⟨_,hac,hbc,hfa,hfb,hfc,_,hnac,hnbc⟩ := hc
      have hcY := D.claims.partner_of_K (squareFree_of_evenHoleFree hG)
        hm hfb hfc hbc hnbc hb.1 (attachment_of_residual_neighbor hm hfc hno)
      exact D.claims.hats_incompatible (squareFree_of_evenHoleFree hG)
        hm hfa hfc hac hnac ha hcY
    exact ⟨a,ha,b,hb,c,hcM,hc⟩
  have orient {a b c : V} (hc : ClawAt G f a b c) (h : New a b) :
      ∃ y ∈ originalY G H, ∃ k ∈ R.largeClass 1,
        ∃ w ∈ antineighborhood G H, ClawAt G f y k w := by
    rcases h with h|h
    · exact finish hc h.1 h.2
    · exact finish (swap hc) h.2 h.1
  obtain ⟨a,b,c,hc⟩ := hclaw
  have hnew : New a b ∨ New b c ∨ New c a := by
    by_contra hn
    have hnoAB : ¬ New a b := fun h => hn (Or.inl h)
    have hnoBC : ¬ New b c := fun h => hn (Or.inr (Or.inl h))
    have hnoCA : ¬ New c a := fun h => hn (Or.inr (Or.inr h))
    let J := R.completedGraph hG D
    let e (x : G.neighborSet f) : (Hᶜ : Set V) ⊕ Bool :=
      Sum.inl ⟨x,fun ht => hm.2 x ht x.property⟩
    let a' := e ⟨a,hc.2.2.2.1⟩
    let b' := e ⟨b,hc.2.2.2.2.1⟩
    let c' := e ⟨c,hc.2.2.2.2.2.1⟩
    have inj : Function.Injective e := by
      intro x y he
      have hv : (x:V) = y := by simpa [e] using he
      exact Subtype.ext hv
    have noedge (x y : G.neighborSet f) (h : ¬ G.Adj (x:V) (y:V))
        (hnew : ¬ New (x:V) (y:V)) : ¬ J.Adj (e x) (e y) := by
      rintro (ha|ha|ha)
      · exact h ha
      · exact hnew (Or.inr ha)
      · exact hnew (Or.inl ha)
    have hcl : ClawAt J (Sum.inl ⟨f,hm.1⟩) a' b' c' := by
      refine ⟨?_,?_,?_,Or.inl hc.2.2.2.1,Or.inl hc.2.2.2.2.1,
        Or.inl hc.2.2.2.2.2.1,?_,?_,?_⟩
      · exact fun he => hc.1 (congrArg Subtype.val (inj he))
      · exact fun he => hc.2.1 (congrArg Subtype.val (inj he))
      · exact fun he => hc.2.2.1 (congrArg Subtype.val (inj he))
      · exact noedge _ _ hc.2.2.2.2.2.2.1 hnoAB
      · exact noedge _ _ hc.2.2.2.2.2.2.2.1
          (fun h => hnoCA (h.elim (fun h => Or.inr ⟨h.2,h.1⟩)
            (fun h => Or.inl ⟨h.2,h.1⟩)))
      · exact noedge _ _ hc.2.2.2.2.2.2.2.2 hnoBC
    exact not_bisimplicial_of_claw hcl hgood
  rcases hnew with h|h|h
  · exact orient hc h
  · exact orient hc.rotate h
  · exact orient hc.rotate.rotate h

/-- Minimize the number of hat neighbours, then the closed
neighbourhood among those minimizers. Five-wheel descent preserves
the first minimum, so the selected vertex has an original claw.

Manuscript proof: `thm:hole-induction`.
-/
theorem HatRim.exists_critical_pivot {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hH : IsHole G H) (D : HoleCounterexampleData G H)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m)
    (hnd : (antineighborhood G H).Nonempty)
    [Fintype (Hᶜ : Set V)] :
    ∃ f y k b, CriticalHatPivot G R (R.goodFamily hG D) f y k b := by
  classical
  let F := R.goodFamily hG D
  let Count (v : V) := (supportIn G (originalY G H) v).ncard
  let Q (n : ℕ) := ∃ v ∈ F, Count v = n
  obtain ⟨m,hm⟩ := R.goodFamily_nonempty hG hsmall D hnd
  have hex : ∃ n, Q n := ⟨Count m,m,hm,rfl⟩
  let A : Set V := {v | v ∈ F ∧ Count v = Nat.find hex}
  obtain ⟨w,hw,hwN⟩ := Nat.find_spec hex
  obtain ⟨f,hf,hmin⟩ := exists_minimal_closed_neighborhood (G:=G)
    (show A.Nonempty from ⟨w,hw,hwN⟩)
  have hfF : f ∈ F := hf.1
  have hfCount : Count f = Nat.find hex := hf.2
  have hhatmin (v : V) (hv : v ∈ F) : Count f ≤ Count v := by
    rw [hfCount]
    exact Nat.find_min' hex (show Q (Count v) from ⟨v,hv,rfl⟩)
  have hfM : f ∈ antineighborhood G H := by
    obtain ⟨hm,_⟩ := hfF
    exact hm
  have hfY : f ∉ originalY G H :=
    fun hy => Set.disjoint_left.mp originalY_disjoint hfM hy
  have hHn : H.Nonempty := by
    let i : Fin R.n := ⟨0,by have := R.hn; omega⟩
    exact ⟨R.f i,R.mem_of_range ⟨i,rfl⟩⟩
  have hHc : CutConnected G H := hole_cutConnected hH
  have hnoWheel : ¬ HasFiveWheel G f := by
    intro hwheel
    obtain ⟨w,hwM,hwf,hstrict⟩ :=
      fiveWheel_descent_in_counterexample hG hsmall hHn hHc hbad hfM hwheel
    have hwF := R.goodFamily_of_closed_subset hG D hfF hwf.ne.symm hstrict.1
    have hsub := support_subset_of_closed_subset hfY hstrict.1
    have hle : Count w ≤ Count f := Set.ncard_le_ncard hsub
    have hwA : w ∈ A := ⟨hwF,(le_antisymm hle (hhatmin w hwF)).trans hfCount⟩
    exact hmin w hwA hstrict
  have hclaw : ∃ a b c, ClawAt G f a b c := by
    by_contra hn
    exact hbad f hfM (bisimplicial_of_no_claw_no_fiveWheel (squareFree_of_evenHoleFree hG) hn hnoWheel)
  obtain ⟨y,hy,k,hk,b,hb,hc⟩ := R.claw_of_goodFamily hG D hfF hclaw
  exact ⟨f,y,k,b,hfF,hy,hk,hb,hc,hhatmin⟩

end EvenHoleFreeGraphs
