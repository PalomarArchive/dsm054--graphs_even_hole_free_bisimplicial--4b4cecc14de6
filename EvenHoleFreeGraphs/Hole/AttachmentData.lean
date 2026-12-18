module

public import EvenHoleFreeGraphs.Hole.AttachmentParity
public import EvenHoleFreeGraphs.Core.Attachments
public import EvenHoleFreeGraphs.Core.LocalObstructions

/-! Attachment classes and the structural interface used by the protected-hole proof. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A hat at the hole edge `xy`: `v` outside `H` sees exactly `x` and `y` on `H`. -/
def HatAt (G : SimpleGraph V) (H : Set V) (v x y : V) : Prop :=
  v ∉ H ∧ x ∈ H ∧ y ∈ H ∧ G.Adj x y ∧
    ∀ h ∈ H, G.Adj v h ↔ h = x ∨ h = y

/-- A clone: `v` outside `H` sees exactly three consecutive hole vertices `x`, `y`, `z`
on `H`, with `y` in the middle. -/
def CloneAt (G : SimpleGraph V) (H : Set V) (v y : V) : Prop :=
  v ∉ H ∧ y ∈ H ∧ ∃ x ∈ H, ∃ z ∈ H,
    x ≠ z ∧ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
    ∀ h ∈ H, G.Adj v h ↔ h = x ∨ h = y ∨ h = z

/-- Leaf attachments: vertices `v` that are leaves at some hole vertex. -/
def originalX (G : SimpleGraph V) (H : Set V) : Set V :=
  {v | ∃ h, LeafAt G H v h}

/-- Hat attachments: vertices `v` that are hats at some hole edge. -/
def originalY (G : SimpleGraph V) (H : Set V) : Set V :=
  {v | ∃ x y, HatAt G H v x y}

/-- Clone attachments: vertices `v` that are clones at some hole vertex. -/
def originalC (G : SimpleGraph V) (H : Set V) : Set V :=
  {v | ∃ h, CloneAt G H v h}

/-- Large attachments: at least three rim neighbours. -/
def originalK (G : SimpleGraph V) (H : Set V) : Set V :=
  {v | v ∉ H ∧ 3 ≤ (supportIn G H v).ncard}

/-- The nonclone large attachments. -/
def originalB (G : SimpleGraph V) (H : Set V) : Set V :=
  originalK G H \ originalC G H

/-- `h` is a one-base: some attachment is a leaf or a clone at `h`. -/
def OneBase (G : SimpleGraph V) (H : Set V) (h : V) : Prop :=
  ∃ v, LeafAt G H v h ∨ CloneAt G H v h

/-- `x,y` is a two-base: some attachment is a hat at the hole edge `xy`. -/
def TwoBase (G : SimpleGraph V) (H : Set V) (x y : V) : Prop :=
  ∃ v, HatAt G H v x y

/-- The covering direction of the attachment partition.
The reverse inclusion follows immediately from the definitions. -/
def AttachmentClassification (G : SimpleGraph V) (H : Set V) : Prop :=
  attachments G H ⊆ originalX G H ∪ originalY G H ∪ originalK G H

/-- Structural claims about the attachment classes of `H` used in the replacement
argument. Each is derived from the counterexample hypotheses rather than assumed. -/
structure AttachmentGeometry (G : SimpleGraph V) (H : Set V) : Prop where
  classification : AttachmentClassification G H
  oneBase_clique : G.IsClique {h | OneBase G H h}
  hat_base_unique : ∀ x y s t, TwoBase G H x y → TwoBase G H s t →
    ({x, y} : Set V) = {s, t}
  oneBase_sees_large : ∀ h, OneBase G H h → ∀ v ∈ originalK G H, G.Adj v h
  hat_base_not_oneBase : ∀ x y, TwoBase G H x y → ¬ OneBase G H x ∧ ¬ OneBase G H y
  large_clique : G.IsClique (originalK G H)

/-- Three distinct members give a lower bound of three on set size. -/
theorem three_le_ncard_of_members {S : Set V} {x y z : V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ S.ncard :=
  (Set.two_lt_ncard (Set.toFinite S)).mpr ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩

omit [Fintype V] in
/-- A large attachment has at least three rim neighbours. -/
theorem originalK_card {H : Set V} {v : V}
    (hv : v ∈ originalK G H) : 3 ≤ (supportIn G H v).ncard :=
  hv.2

/-- Every clone has at least three rim neighbours. -/
theorem originalC_subset_originalK {H : Set V} :
    originalC G H ⊆ originalK G H := by
  rintro v ⟨y,hv,hy,x,hx,z,hz,hxz,hxy,hyz,_,hadj⟩
  exact ⟨hv,three_le_ncard_of_members
    ⟨(hadj x hx).2 (Or.inl rfl),hx⟩
    ⟨(hadj y hy).2 (Or.inr (Or.inl rfl)),hy⟩
    ⟨(hadj z hz).2 (Or.inr (Or.inr rfl)),hz⟩ hxy.ne hxz hyz.ne⟩

/-- The large class is partitioned into clones and nonclones. -/
theorem originalK_eq_union {H : Set V} :
    originalK G H = originalB G H ∪ originalC G H := by
  classical
  ext v
  constructor
  · intro hv
    by_cases hc : v ∈ originalC G H
    · exact Or.inr hc
    · exact Or.inl ⟨hv,hc⟩
  · rintro (hb|hc)
    · exact hb.1
    · exact originalC_subset_originalK hc

/-- A large attachment is an attachment of `H`. -/
theorem originalK_attachment {H : Set V} {k : V}
    (hk : k ∈ originalK G H) : k ∈ attachments G H := by
  have hpos : 0 < (supportIn G H k).ncard := by
    have := originalK_card hk
    omega
  obtain ⟨x,hx⟩ := (Set.ncard_pos (s := supportIn G H k)).1 hpos
  exact ⟨hk.1,x,hx.2,hx.1⟩

omit [Fintype V] in
/-- The antineighbourhood of `H` and the large attachments are disjoint. -/
theorem originalK_disjoint {H : Set V} :
    Disjoint (antineighborhood G H) (originalK G H) := by
  apply Set.disjoint_left.mpr
  intro v hvM hvK
  have he : supportIn G H v = ∅ := by
    ext h
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hh
    exact hvM.2 h hh.2 hh.1
  have h := originalK_card hvK
  rw [he, Set.ncard_empty] at h
  omega

omit [Fintype V] in
/-- The antineighbourhood of `H` and the hat attachments are disjoint. -/
theorem originalY_disjoint {H : Set V} :
    Disjoint (antineighborhood G H) (originalY G H) := by
  apply Set.disjoint_left.mpr
  intro v hvM hvY
  obtain ⟨x,y,_,hx,hy,hxy,hhat⟩ := hvY
  exact hvM.2 x hx ((hhat x hx).2 (Or.inl rfl))

end EvenHoleFreeGraphs
