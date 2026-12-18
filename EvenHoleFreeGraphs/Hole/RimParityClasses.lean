module

public import EvenHoleFreeGraphs.Hole.LargeRimRoutes

/-! The two rim-route parity classes. Route parity, rather than
connector parity, is the convention: zero means X_P or K⁺. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The parity of a leaf route is one plus its normalized index. -/
def HatRim.leafClass {H : Set V} (R : HatRim G H) (ε : ℕ) : Set V :=
  {x | ∃ i : Fin R.n, LeafAt G H x (R.f i) ∧ (i.val+1)%2=ε}

/-- The class of large attachments having certified routes of the
given parity from every hat. The avoidance set contains all leaf bases. -/
def HatRim.largeClass {H : Set V} (R : HatRim G H) (ε : ℕ) : Set V :=
  {b | b ∈ originalK G H ∧ ∀ y ∈ originalY G H,
    Nonempty (RimRoute R y b (leafBases G H) ε)}

omit [Fintype V] in
/-- The two leaf classes cover all leaf attachments. -/
theorem HatRim.leafClass_union {H : Set V} (R : HatRim G H) :
    R.leafClass 0 ∪ R.leafClass 1 = originalX G H := by
  ext x
  constructor
  · rintro (⟨i,hi,_⟩|⟨i,hi,_⟩)
    · exact ⟨R.f i,hi⟩
    · exact ⟨R.f i,hi⟩
  · rintro ⟨a,ha⟩
    have h := ha.2.1
    rw [← R.range_eq] at h
    obtain ⟨i,hi⟩ := h
    have hx : LeafAt G H x (R.f i) := hi.symm ▸ ha
    have hp : (i.val+1)%2=0 ∨ (i.val+1)%2=1 := by omega
    exact hp.elim (fun h => Or.inl ⟨i,hx,h⟩) (fun h => Or.inr ⟨i,hx,h⟩)

omit [Fintype V] in
/-- A leaf has a unique base, and therefore a unique route parity. -/
theorem HatRim.leafClass_disjoint {H : Set V} (R : HatRim G H) :
    Disjoint (R.leafClass 0) (R.leafClass 1) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,hi,hpi⟩ ⟨j,hj,hpj⟩
  have h : R.f j=R.f i := (hi.2.2 _ hj.2.1).1 ((hj.2.2 _ hj.2.1).2 rfl)
  have he := R.f.injective h
  rw [he] at hpj
  omega

omit [Fintype V] in
/-- Within one parity class all leaves have the same base. -/
theorem HatRim.leafClass_same_base {H : Set V} (R : HatRim G H)
    (c : AttachmentGeometry G H) {x y : V} {i j : Fin R.n} {ε : ℕ}
    (hx : LeafAt G H x (R.f i)) (hy : LeafAt G H y (R.f j))
    (hi : (i.val+1)%2=ε) (hj : (j.val+1)%2=ε) : i=j := by
  by_contra hne
  have h := R.leaf_indices_adjacent c hx hy hne
  omega

omit [Fintype V] in
/-- The opposite-parity leaf bases are avoided by one of the two
hat-to-leaf routes. They are all on the same side of the given base.

Opposite-base avoidance in (R3).

Manuscript proof: `lem:rim-parity-table`.
-/
theorem HatRim.leafClass_route {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {y x : V} {ε : ℕ} (hy : y ∈ originalY G H) (hx : x ∈ R.leafClass ε) :
    Nonempty (RimRoute R y x
      {a | ∃ z ∈ R.leafClass (1-ε), LeafAt G H z a} ε) := by
  classical
  obtain ⟨k,hk,hpk⟩ := hx
  let A : Set V := {a | ∃ z ∈ R.leafClass (1-ε), LeafAt G H z a}
  have he : ε ≤ 1 := by omega
  have ha (a : V) (haA : a ∈ A) :
      ∃ j : Fin R.n, R.f j=a ∧ 2 ≤ j.val ∧ j.val≠k.val := by
    obtain ⟨z,⟨j,hj,hpj⟩,hza⟩ := haA
    have hbase : R.f j=a := (hza.2.2 _ hj.2.1).1 ((hj.2.2 _ hj.2.1).2 rfl)
    refine ⟨j,hbase,R.leaf_index_ge_two c hj,?_⟩
    intro h
    omega
  have hone (a b : V) (haA : a ∈ A) (hbA : b ∈ A) : a=b := by
    obtain ⟨z,⟨i,hi,hpi⟩,hza⟩ := haA
    obtain ⟨w,⟨j,hj,hpj⟩,hwb⟩ := hbA
    have hia : R.f i=a := (hza.2.2 _ hi.2.1).1 ((hi.2.2 _ hi.2.1).2 rfl)
    have hjb : R.f j=b := (hwb.2.2 _ hj.2.1).1 ((hj.2.2 _ hj.2.1).2 rfl)
    exact hia.symm.trans ((congrArg R.f (R.leafClass_same_base c hi hj hpi hpj)).trans hjb)
  have hside : (∀ a ∈ A, ∀ j : Fin R.n, R.f j=a → k.val < j.val) ∨
      (∀ a ∈ A, ∀ j : Fin R.n, R.f j=a → j.val < k.val) := by
    by_cases hA : A.Nonempty
    · obtain ⟨a,haA⟩ := hA
      obtain ⟨i,hi,hi2,hine⟩ := ha a haA
      by_cases h : k.val < i.val
      · refine Or.inl ?_
        intro b hb j hj
        have eq : j=i := R.f.injective (hj.trans ((hone b a hb haA).trans hi.symm))
        rwa [eq]
      · refine Or.inr ?_
        intro b hb j hj
        have eq : j=i := R.f.injective (hj.trans ((hone b a hb haA).trans hi.symm))
        rw [eq]
        omega
    · exact Or.inl (fun a ha _ _ => False.elim (hA ⟨a,ha⟩))
  obtain ⟨C⟩ := R.hat_leaf_route hG c hy hk A ha hside
  exact ⟨⟨C.l,C.r,C.ordered,C.bounded,C.span,C.rev,C.leftContact,C.rightContact,
    C.misses,C.parity.trans hpk⟩⟩

/-- The two large classes cover all large attachments. -/
theorem HatRim.largeClass_union {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H) :
    R.largeClass 0 ∪ R.largeClass 1 = originalK G H := by
  ext b
  constructor
  · rintro (h|h)
    · exact h.1
    · exact h.1
  · intro hb
    obtain ⟨ε,he,hroute⟩ := R.large_route_family hG c hb
    have h : ε=0 ∨ ε=1 := by omega
    rcases h with rfl|rfl
    · exact Or.inl ⟨hb,hroute⟩
    · exact Or.inr ⟨hb,hroute⟩

/-- Hats have fewer than three rim contacts. -/
theorem originalY_not_K {H : Set V} {y : V} (hy : y ∈ originalY G H) :
    y ∉ originalK G H := by
  intro hk
  obtain ⟨a,b,_,ha,hb,hab,hcontacts⟩ := hy
  have hsub : supportIn G H y ⊆ ({a,b} : Set V) :=
    fun t ht => (hcontacts t ht.2).1 ht.1
  have h := Set.ncard_le_ncard hsub
  rw [Set.ncard_pair hab.ne] at h
  have h' := originalK_card hk
  omega

/-- A connector through the connected effective residual ensures
that a large attachment cannot have both route parities. -/
theorem HatRim.largeClass_disjoint {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H) :
    Disjoint (R.largeClass 0) (R.largeClass 1) := by
  apply Set.disjoint_left.mpr
  intro b hb0 hb1
  obtain ⟨y,hy⟩ := D.hats
  have hne : y≠b := fun h => originalY_not_K hy (h.symm ▸ hb0.1)
  obtain ⟨P,hP⟩ := exists_inducedPath_through D.residualConnected
    (D.effective y (originalY_attachment hy))
    (D.effective b (originalK_attachment hb0.1))
  have hp : 1 ≤ P.length := by
    by_contra hn
    have h0 : P.length=0 := by omega
    have hlast : P.vertexAt 0=b := by rw [← h0,P.vertexAt_last]
    exact hne (P.vertexAt_zero.symm.trans hlast)
  obtain ⟨C0⟩ := hb0.2 y hy
  obtain ⟨C1⟩ := hb1.2 y hy
  have h0 := C0.connector_parity hG (originalY_attachment hy).1
    (originalK_attachment hb0.1).1 P hp hP
  have h1 := C1.connector_parity hG (originalY_attachment hy).1
    (originalK_attachment hb0.1).1 P hp hP
  omega

/-- Odd large-attachment routes exclude all hat edges. -/
theorem HatRim.largeClass_one_anticomplete {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) :
    Anticomplete G (R.largeClass 1) (originalY G H) := by
  intro b hb y hy h
  obtain ⟨C⟩ := hb.2 y hy
  exact C.nonadjacent_of_odd hG (originalY_attachment hy).1
    (originalK_attachment hb.1).1 h.symm

/-- Apply a rim route to any original exterior path, provided its
interior misses the allowed rim vertices. This includes paths
through other attachments, not just paths through the residual. -/
theorem RimRoute.exterior_parity {H A : Set V} {R : HatRim G H}
    {x y : V} {ε : ℕ} (C : RimRoute R x y A ε)
    (hG : EvenHoleFree G) (hx : x ∉ H) (hy : y ∉ H)
    (hne : x≠y) (hno : ¬ G.Adj x y)
    (P : InducedPath G x y)
    (hd : Disjoint P.interior H)
    (ha : Anticomplete G P.interior (H\A)) :
    P.length%2≠ε := by
  obtain ⟨Q,hQL,hQI,hpar⟩ := C.exists_bypass hx hy hne hno
  have hp := P.two_le_length hne hno
  have hq := Q.two_le_length hne hno
  have he := two_paths_opposite_parity hG P Q hp hq
    (Set.disjoint_left.mpr (fun t ht hu => Set.disjoint_left.mp hd ht (hQI hu).1))
    (fun u hu v hv => ha u hu v (hQI hv))
  rwa [hpar] at he

end EvenHoleFreeGraphs
