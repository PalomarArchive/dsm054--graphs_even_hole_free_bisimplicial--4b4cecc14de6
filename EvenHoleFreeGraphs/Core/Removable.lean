module

public import EvenHoleFreeGraphs.Core.PathOperations

/-! Removable vertices of a connected set. A connected set with only two removable
vertices is an induced path between them. Used in the five-wheel argument
(`lem:five-wheel`). -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- If `T ⊊ S` is a nonempty connected subset of a connected set `S`, some
vertex `x ∈ S \ T` can be deleted from `S` leaving a connected set.

Manuscript proof: `lem:five-wheel`.
-/
theorem CutConnected.exists_removable_outside {S T : Set V}
    (hS : CutConnected G S) (hT : CutConnected G T)
    (hne : T.Nonempty) (hsub : T ⊆ S) (hproper : T ≠ S) :
    ∃ x ∈ S, x ∉ T ∧ CutConnected G (S \ ({x} : Set V)) := by
  classical
  let P (n : ℕ) : Prop := ∃ U : Set V,
    T ⊆ U ∧ U ⊆ S ∧ U ≠ S ∧ CutConnected G U ∧
      (S \ U).ncard = n
  have hex : ∃ n, P n := ⟨(S \ T).ncard,T,Set.Subset.rfl,hsub,hproper,hT,rfl⟩
  obtain ⟨U,hTU,hUS,hUne,hUC,hcard⟩ := Nat.find_spec hex
  have hUn : U.Nonempty := hne.mono hTU
  have hcontact : ∃ x ∈ S \ U, HasContact G x U := by
    by_contra hn
    have hclosed : ∀ x ∈ S ∩ U, ∀ y ∈ S, G.Adj x y → y ∈ U := by
      intro x hx y hy hadj
      by_contra hyU
      exact hn ⟨y,⟨hy,hyU⟩,x,hx.2,hadj.symm⟩
    exact hUne (Set.Subset.antisymm hUS
      (hS U (by obtain ⟨x,hx⟩ := hUn; exact ⟨x,hUS hx,hx⟩) hclosed))
  obtain ⟨x,hx,hxU⟩ := hcontact
  have hEq : insert x U = S := by
    by_contra hn
    have hsub' : insert x U ⊆ S := by
      intro y hy
      rcases hy with he | he
      · exact he.symm ▸ hx.1
      · exact hUS he
    have hdiff : S \ insert x U ⊂ S \ U := by
      refine ⟨?_,?_⟩
      · intro y hy
        exact ⟨hy.1,fun h => hy.2 (Or.inr h)⟩
      · intro h
        exact (h hx).2 (Or.inl rfl)
    have hlt := Set.ncard_lt_ncard hdiff (Set.toFinite _)
    have hle := Nat.find_min' hex
      (show P (S \ insert x U).ncard from
        ⟨insert x U,fun _ h => Or.inr (hTU h),hsub',hn,
          hUC.insert_contact hxU,rfl⟩)
    omega
  have hU : S \ ({x} : Set V) = U := by
    rw [← hEq]
    ext y
    constructor
    · rintro ⟨h,hn⟩
      exact h.resolve_left hn
    · intro h
      exact ⟨Or.inr h,fun he => hx.2 (he ▸ h)⟩
  exact ⟨x,hx.1,fun h => hx.2 (hTU h),hU.symm ▸ hUC⟩

/-- A nontrivial connected set has two different removable vertices.

Manuscript proof: `lem:five-wheel`.
-/
theorem CutConnected.exists_two_removable {S : Set V}
    (hS : CutConnected G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      CutConnected G (S \ ({x} : Set V)) ∧
      CutConnected G (S \ ({y} : Set V)) := by
  have hsingle (u : V) (hu : u ∈ S) : ({u} : Set V) ⊆ S :=
    fun _ h => (show _ = u from h).symm ▸ hu
  have hproper : ({u} : Set V) ≠ S := by
    intro h
    have he : v ∈ ({u} : Set V) := h.symm ▸ hv
    exact huv (show v = u from he).symm
  obtain ⟨x,hx,hxu,hxC⟩ := hS.exists_removable_outside
    (cutConnected_singleton u) (Set.singleton_nonempty u) (hsingle u hu) hproper
  have hproper' : ({x} : Set V) ≠ S := by
    intro h
    have he : u ∈ ({x} : Set V) := h.symm ▸ hu
    exact hxu (show u = x from he).symm
  obtain ⟨y,hy,hyx,hyC⟩ := hS.exists_removable_outside
    (cutConnected_singleton x) (Set.singleton_nonempty x) (hsingle x hx) hproper'
  exact ⟨x,hx,y,hy,fun h => hyx h.symm,hxC,hyC⟩

/-- A connected set whose only removable vertices are `x` and `y` is the support
of an induced path between them. Indeed any proper connected path between them
would leave another removable vertex outside.

Manuscript proof: `lem:five-wheel`.
-/
theorem CutConnected.path_of_only_two_removable {S : Set V}
    (hS : CutConnected G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (honly : ∀ z ∈ S, CutConnected G (S \ ({z} : Set V)) → z = x ∨ z = y) :
    ∃ P : InducedPath G x y, P.support = S := by
  obtain ⟨P,hP⟩ := exists_inducedPath_in_cutConnected hS hx hy
  refine ⟨P,?_⟩
  by_contra hn
  obtain ⟨z,hz,hzP,hzC⟩ := hS.exists_removable_outside
    P.support_connected ⟨x,⟨0,P.first⟩⟩ hP hn
  rcases honly z hz hzC with h | h
  · exact hzP (h.symm ▸ (show x ∈ P.support from ⟨0,P.first⟩))
  · exact hzP (h.symm ▸ (show y ∈ P.support from ⟨Fin.last _,P.last⟩))


end EvenHoleFreeGraphs
