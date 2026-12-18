module

public import EvenHoleFreeGraphs.Hole.PivotComponent
public import EvenHoleFreeGraphs.Induction.LocalProtection

/-! Deeper residual components and the protecting pivot hole.
All boundary arguments take place on the original vertex set. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Residual vertices of the pivot residual that are not adjacent to `f`. -/
def deeperResidual (G : SimpleGraph V) (H : Set V) (f y k : V) : Set V :=
  {m | m ∈ pivotResidual G H y k ∧ ¬ G.Adj f m}

/-- A deeper component: a nonempty, cut-connected subset of `deeperResidual` that is closed under adjacency within that residual. -/
structure DeeperComponent (G : SimpleGraph V) (H : Set V)
    (f y k : V) (D : Set V) : Prop where
  nonempty : D.Nonempty
  subset : D ⊆ deeperResidual G H f y k
  connected : CutConnected G D
  closed : ∀ u ∈ D, ∀ v ∈ deeperResidual G H f y k, G.Adj u v → v ∈ D

omit [Fintype V] in
/-- Localize a vertex of the deeper residual by taking a component
in the induced deeper graph. -/
theorem exists_deeper_component {H : Set V} {f y k m : V}
    (hm : m ∈ deeperResidual G H f y k) :
    ∃ D : Set V, DeeperComponent G H f y k D ∧ m ∈ D := by
  classical
  let S := deeperResidual G H f y k
  let J := G.induce S
  let m' : S := ⟨m,hm⟩
  have hm' : m' ∈ antineighborhood J (∅ : Set S) := by simp [antineighborhood]
  obtain ⟨E,hE,hEc,hmE⟩ := exists_protected_component hm'
  let D : Set V := Subtype.val '' E
  have hsub : D ⊆ S := by rintro _ ⟨x,_,rfl⟩; exact x.property
  refine ⟨D,⟨⟨m,m',hmE,rfl⟩,hsub,?_,?_⟩,m',hmE,rfl⟩
  · intro T hhit hclosed z hz
    obtain ⟨w,⟨x,hx,rfl⟩,hwT⟩ := hhit
    have hhit' : (E∩(Subtype.val ⁻¹' T)).Nonempty := ⟨x,hx,hwT⟩
    have hEsub := hEc (Subtype.val ⁻¹' T) hhit' (by
      intro a ha b hb hab
      exact hclosed a ⟨⟨a,ha.1,rfl⟩,ha.2⟩ b ⟨b,hb,rfl⟩ hab)
    obtain ⟨z',hz',rfl⟩ := hz
    exact hEsub hz'
  · rintro u ⟨u',hu',rfl⟩ v hv huv
    let v' : S := ⟨v,hv⟩
    have hvE := hE.closed u' hu' v' (by simp [antineighborhood]) huv
    exact ⟨v',hvE,rfl⟩

/-- The odd hat--large route closed through f is a protecting hole.
It contains y,k,f, only original rim vertices besides these,
and a common hat contact; another hat contact is omitted. -/
theorem HatRim.exists_pivot_protecting_hole {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {f y k : V} (hf : f ∈ antineighborhood G H)
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hfy : G.Adj f y) (hfk : G.Adj f k) :
    ∃ Q : Set V, IsHole G Q ∧ y ∈ Q ∧ k ∈ Q ∧ f ∈ Q ∧
      Q ⊆ H∪({y,k,f} : Set V) ∧
      (∀ z ∈ originalY G H, HasContact G z Q) ∧ (H\Q).Nonempty := by
  have hne : y≠k := fun he => originalY_not_K hy (he.symm ▸ hk.1)
  have hno : ¬ G.Adj y k := fun h => R.largeClass_one_anticomplete hG k hk y hy h.symm
  obtain ⟨C⟩ := hk.2 y hy
  obtain ⟨A,hAL,hAI,hpar⟩ := C.exists_bypass (originalY_attachment hy).1
    (originalK_attachment hk.1).1 hne hno
  obtain ⟨P,hPL,hPI⟩ := exists_two_edge_path hfy.symm hfk hne hno
  have hp : 2 ≤ P.length := by omega
  have ha : 2 ≤ A.length := A.two_le_length hne hno
  have hAH : A.interior ⊆ H := fun _ h => (hAI h).1
  let Q := P.support ∪ A.interior
  have hQ : IsHole G Q := ⟨_,two_paths_hole_exact P A hp ha
    (Set.disjoint_left.mpr (by
      intro z hz hz'
      rw [hPI] at hz
      have he : z=f := hz
      exact hf.1 (he ▸ hAH hz')))
    (by
      intro z hz t ht hzt
      rw [hPI] at hz
      have he : z=f := hz
      exact hf.2 t (hAH ht) (he ▸ hzt))⟩
  have hyQ : y ∈ Q := Or.inl (P.mem_support_iff_index.mpr ⟨0,Nat.zero_le _,P.vertexAt_zero⟩)
  have hkQ : k ∈ Q := Or.inl (P.mem_support_iff_index.mpr ⟨P.length,le_rfl,P.vertexAt_last⟩)
  have hfQ : f ∈ Q := by
    have h : f ∈ P.interior := by rw [hPI]; exact rfl
    obtain ⟨i,_,_,he⟩ := h
    exact Or.inl ⟨i,he⟩
  have hsub : Q ⊆ H∪({y,k,f} : Set V) := by
    intro z hz
    rcases hz with hz|hz
    · rcases P.support_endpoint_or_interior hz with he|he|he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl he))
      · rw [hPI] at he
        exact Or.inr (Or.inr (Or.inr he))
    · exact Or.inl (hAH hz)
  let t := A.vertexAt 1
  have htI : t ∈ A.interior := A.vertexAt_interior (by omega) (by omega)
  have htH := hAH htI
  have hyt : G.Adj y t := by
    have h := (A.vertexAt_adj_iff (Nat.zero_le _) (by omega : 1 ≤ A.length)).2 (Or.inl rfl)
    rwa [A.vertexAt_zero] at h
  have hhat (z : V) (hz : z ∈ originalY G H) : HasContact G z Q := by
    have hh : t ∈ Set.range R.f :=
      Eq.mpr (congrArg (fun A : Set V => t ∈ A) R.range_eq) htH
    obtain ⟨i,hi⟩ := hh
    have h := (normalized_hat_contact R.hn R.f R.range_eq c R.hat hy i).1 (hi.symm ▸ hyt)
    exact ⟨t,Or.inr htI,hi ▸ (normalized_hat_contact R.hn R.f R.range_eq c R.hat hz i).2 h⟩
  refine ⟨Q,hQ,hyQ,hkQ,hfQ,hsub,hhat,?_⟩
  let i : Fin R.n := ⟨0,by have := R.hn; omega⟩
  let j : Fin R.n := ⟨1,by have := R.hn; omega⟩
  have hiH : R.f i ∈ H := R.mem_of_range ⟨i,rfl⟩
  have hjH : R.f j ∈ H := R.mem_of_range ⟨j,rfl⟩
  have hnotP (z : V) (hz : z ∈ H) : z ∉ P.support := by
    intro hs
    rcases P.support_endpoint_or_interior hs with he|he|he
    · exact (originalY_attachment hy).1 (he ▸ hz)
    · exact (originalK_attachment hk.1).1 (he ▸ hz)
    · rw [hPI] at he
      exact hf.1 ((show z=f from he) ▸ hz)
  by_contra hn
  have hall (z : V) (hz : z ∈ H) : z ∈ Q := by
    by_contra h
    exact hn ⟨z,hz,h⟩
  have hiA := (hall _ hiH).resolve_left (hnotP _ hiH)
  have hjA := (hall _ hjH).resolve_left (hnotP _ hjH)
  have hsupport (z : V) (hz : z ∈ A.interior) : z ∈ A.support := by
    obtain ⟨l,_,_,he⟩ := hz
    exact ⟨l,he⟩
  have hi := A.first_neighbor_of_support (hsupport _ hiA) (R.hat_common_contact c hy false)
  have hj := A.first_neighbor_of_support (hsupport _ hjA) (R.hat_common_contact c hy true)
  have he := congrArg Fin.val (R.f.injective (hi.trans hj.symm))
  change 0=1 at he
  omega

omit [Fintype V] in
/-- A deeper component meeting the selected pivot component lies
entirely in it, by residual closure. No global connectedness of
the pivot residual is needed. -/
theorem DeeperComponent.subset_pivot_of_contact {H : Set V} {R : HatRim G H}
    {f y k : V} {C D : Set V}
    (hD : DeeperComponent G H f y k D)
    (E : PivotResidualComponent R f y k C)
    (hhit : (D ∩ C).Nonempty) : D ⊆ C :=
  hD.connected C hhit (fun u hu v hv huv =>
    E.closed u hu.2 v (Or.inl (Or.inl (hD.subset hv).1)) huv)

omit [Fintype V] in
/-- Within the selected component, no odd pivot leaf has a
residual neighbour. Only local closure and exclusion of odd
leaves are required. -/
theorem HatRim.odd_pivot_leaf_misses_component {H : Set V} (R : HatRim G H)
    {f y k : V} {C : Set V} (E : PivotResidualComponent R f y k C)
    (hodd : Disjoint C (R.leafClass 1)) :
    Anticomplete G (R.pivotLeaves y k 1) C := by
  intro x hx m hm hxm
  exact Set.disjoint_left.mp hodd (E.closed m hm x (Or.inr hx) hxm.symm) hx.1

/-- A deeper component inside the selected pivot component must
contact an even leaf. The protecting-hole contradiction is local.

Manuscript statement: `lem:deeper-leaf`.
-/
theorem HatRim.deeper_component_contacts_leaf_local {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (D₀ : HoleCounterexampleData G H)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m)
    {f y k : V} {C D : Set V}
    (E : PivotResidualComponent R f y k C)
    (hodd : Disjoint C (R.leafClass 1))
    (hD : DeeperComponent G H f y k D) (hDC : D ⊆ C)
    (hf : f ∈ antineighborhood G H)
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hfy : G.Adj f y) (hfk : G.Adj f k) :
    ∃ x ∈ R.pivotLeaves y k 0, HasContact G x D := by
  classical
  by_contra hn
  obtain ⟨Q,hQ,hyQ,hkQ,hfQ,hsub,hhat,homit⟩ :=
    R.exists_pivot_protecting_hole hG D₀.claims hf hy hk hfy hfk
  have hDM : D ⊆ antineighborhood G H := fun _ h => (hD.subset h).1.1
  have hsep (m : V) (hm : m ∈ D) : m ∈ antineighborhood G Q := by
    have hd := hD.subset hm
    have hmf : m≠f := fun e => hd.1.2.1 (e.symm ▸ hfy)
    have hmy : m≠y := fun e => Set.disjoint_left.mp originalY_disjoint (hDM hm) (e.symm ▸ hy)
    have hmk : m≠k := fun e => Set.disjoint_left.mp originalK_disjoint (hDM hm) (e.symm ▸ hk.1)
    refine ⟨?_,?_⟩
    · intro h
      rcases hsub h with h|(h|h|h)
      · exact (hDM hm).1 h
      · exact hmy h
      · exact hmk h
      · exact hmf h
    · intro z hz h
      rcases hsub hz with hH|(e|e|e)
      · exact (hDM hm).2 z hH h
      · exact hd.1.2.1 (e ▸ h)
      · exact hd.1.2.2 (e ▸ h)
      · exact hd.2 (e ▸ h).symm
  have hboundary (t : V) (ht : t ∉ D) (hc : HasContact G t D) :
      t ∈ Q ∨ HasContact G t Q := by
    obtain ⟨m,hm,htm⟩ := hc
    have hmR := (hD.subset hm).1
    by_cases htM : t ∈ antineighborhood G H
    · by_cases hty : G.Adj t y
      · exact Or.inr ⟨y,hyQ,hty⟩
      by_cases htk : G.Adj t k
      · exact Or.inr ⟨k,hkQ,htk⟩
      by_cases htf : G.Adj t f
      · exact Or.inr ⟨f,hfQ,htf⟩
      exact False.elim (ht (hD.closed m hm t ⟨⟨htM,hty,htk⟩,fun h => htf h.symm⟩ htm.symm))
    · have htA := attachment_of_residual_neighbor (hDM hm) htm.symm htM
      rcases D₀.claims.classification htA with (hx|hy')|hk'
      · rw [← R.leafClass_union] at hx
        by_cases hty : G.Adj t y
        · exact Or.inr ⟨y,hyQ,hty⟩
        by_cases htk : G.Adj t k
        · exact Or.inr ⟨k,hkQ,htk⟩
        rcases hx with hp|hq
        · exact False.elim (hn ⟨t,⟨hp,hty,htk⟩,m,hm,htm⟩)
        · exact False.elim (R.odd_pivot_leaf_misses_component E hodd t ⟨hq,hty,htk⟩ m (hDC hm) htm)
      · exact Or.inr (hhat t hy')
      · by_cases eq : t=k
        · exact Or.inl (eq.symm ▸ hkQ)
        · exact Or.inr ⟨k,hkQ,D₀.claims.large_clique hk' hk.1 eq⟩
  obtain ⟨w,hwH,hwQ⟩ := homit
  have hwD : w ∉ D := fun h => (hDM h).1 hwH
  have hwN : ¬ HasContact G w D := by
    rintro ⟨m,hm,hwm⟩
    exact (hDM hm).2 w hwH hwm.symm
  obtain ⟨v,hv,hgood⟩ := exists_bisimplicial_of_local_hole hG hsmall hQ hD.nonempty
    hsep hboundary ⟨w,hwQ,hwD,hwN⟩
  exact hbad v (hDM hv) hgood

end EvenHoleFreeGraphs
