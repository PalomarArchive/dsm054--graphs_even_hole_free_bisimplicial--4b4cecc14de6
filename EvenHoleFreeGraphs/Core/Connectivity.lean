module

public import EvenHoleFreeGraphs.Defs
public import Mathlib.Tactic

/-! Cut-connectivity (closure under internal edges), contact, and their closure
properties under insertion and union. These need no hole or path hypotheses, and
underlie the protected-region and path arguments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Connectivity expressed by closure under internal edges. Nonemptiness
is supplied separately by contact or by the protected-region data. -/
def CutConnected (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ R : Set V, (T ∩ R).Nonempty →
    (∀ x ∈ T ∩ R, ∀ y ∈ T, G.Adj x y → y ∈ R) → T ⊆ R

/-- A vertex has an edge into a set (membership alone is not contact). -/
def HasContact (G : SimpleGraph V) (x : V) (T : Set V) : Prop :=
  ∃ t ∈ T, G.Adj x t

omit [Fintype V] in
/-- A singleton is cut-connected. -/
theorem cutConnected_singleton (z : V) : CutConnected G ({z} : Set V) := by
  intro R hhit _
  obtain ⟨x, hx, hxR⟩ := hhit
  have hxz : x = z := hx
  intro y hy
  have hyz : y = z := hy
  rwa [hyz, ← hxz]

omit [Fintype V] in
/-- A connected set remains connected after adding a vertex with a contact. -/
theorem CutConnected.insert_contact {T : Set V} {z : V}
    (hc : CutConnected G T) (hz : HasContact G z T) :
    CutConnected G (insert z T) := by
  intro R hhit hclosed
  obtain ⟨t, ht, hzt⟩ := hz
  have hTclosed : ∀ x ∈ T ∩ R, ∀ y ∈ T, G.Adj x y → y ∈ R :=
    fun x hx y hy hxy => hclosed x ⟨Or.inr hx.1, hx.2⟩ y (Or.inr hy) hxy
  have hThit : (T ∩ R).Nonempty := by
    obtain ⟨x, hx, hxR⟩ := hhit
    rcases hx with hxz | hxT
    · have hzR : z ∈ R := hxz ▸ hxR
      exact ⟨t, ht, hclosed z ⟨Or.inl rfl, hzR⟩ t (Or.inr ht) hzt⟩
    · exact ⟨x, hxT, hxR⟩
  have hTR := hc R hThit hTclosed
  intro x hx
  rcases hx with hxz | hxT
  · have hzR := hclosed t ⟨Or.inr ht, hTR ht⟩ z (Or.inl rfl) hzt.symm
    exact hxz.symm ▸ hzR
  · exact hTR hxT

omit [Fintype V] in
/-- An interval of consecutive indexed vertices is cut-connected.
Only the forward edges are needed; the index need not describe a hole. -/
theorem cutConnected_indexed_tail {n d : ℕ} (f : Fin n → V)
    (hd : d < n) (T : Set V)
    (hT : ∀ x, x ∈ T ↔ ∃ i : Fin n, d ≤ i.val ∧ f i = x)
    (hadj : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j)) :
    CutConnected G T := by
  intro R hhit hclosed
  have hmem (i : Fin n) (hi : d ≤ i.val) : f i ∈ T :=
    (hT _).2 ⟨i, hi, rfl⟩
  have hsame (i j : Fin n) (hi : d ≤ i.val) (hj : d ≤ j.val)
      (hij : G.Adj (f i) (f j)) : f i ∈ R ↔ f j ∈ R :=
    ⟨fun h => hclosed _ ⟨hmem i hi, h⟩ _ (hmem j hj) hij,
      fun h => hclosed _ ⟨hmem j hj, h⟩ _ (hmem i hi) hij.symm⟩
  have hall : ∀ k : ℕ, ∀ hk : k < n, d ≤ k →
      (f ⟨k, hk⟩ ∈ R ↔ f ⟨d, hd⟩ ∈ R) := by
    intro k
    induction k with
    | zero =>
      intro hk hdk
      have he : d = 0 := by omega
      subst d
      rfl
    | succ k ih =>
      intro hk hdk
      by_cases he : d = k + 1
      · have he' : (⟨k + 1, hk⟩ : Fin n) = ⟨d, hd⟩ := Fin.ext he.symm
        rw [he']
      · have hk' : k < n := by omega
        have hdk' : d ≤ k := by omega
        exact (hsame ⟨k, hk'⟩ ⟨k + 1, hk⟩ hdk' hdk
          (hadj _ _ rfl)).symm.trans (ih hk' hdk')
  obtain ⟨x, hxT, hxR⟩ := hhit
  obtain ⟨i, hi, he⟩ := (hT x).1 hxT
  have hbase : f ⟨d, hd⟩ ∈ R :=
    (hall i.val i.isLt hi).1 (he.symm ▸ hxR)
  intro y hy
  obtain ⟨j, hj, he'⟩ := (hT y).1 hy
  exact he' ▸ (hall j.val j.isLt hj).2 hbase

omit [Fintype V] in
/-- Connected regions joined by an edge have connected union. -/
theorem CutConnected.union_contact
    {S T : Set V} (hS : CutConnected G S) (hT : CutConnected G T)
    {a b : V} (ha : a∈S) (hb : b∈T) (hab : G.Adj a b) :
    CutConnected G (S∪T) := by
  intro R hhit hclosed
  have hSc : ∀ x∈S∩R, ∀ y∈S, G.Adj x y → y∈R :=
    fun x hx y hy h => hclosed x ⟨Or.inl hx.1,hx.2⟩ y (Or.inl hy) h
  have hTc : ∀ x∈T∩R, ∀ y∈T, G.Adj x y → y∈R :=
    fun x hx y hy h => hclosed x ⟨Or.inr hx.1,hx.2⟩ y (Or.inr hy) h
  obtain ⟨x,hx,hxR⟩ := hhit
  have hShit : (S∩R).Nonempty := by
    rcases hx with h | h
    · exact ⟨x,h,hxR⟩
    · have hbR := hT R ⟨x,h,hxR⟩ hTc hb
      exact ⟨a,ha,hclosed b ⟨Or.inr hb,hbR⟩ a (Or.inl ha) hab.symm⟩
  have hSR := hS R hShit hSc
  have hbR := hclosed a ⟨Or.inl ha,hSR ha⟩ b (Or.inr hb) hab
  have hTR := hT R ⟨b,hb,hbR⟩ hTc
  exact fun _ h => h.elim (fun h => hSR h) (fun h => hTR h)

omit [Fintype V] in
/-- Adjoining a set dominated by a connected set preserves connectivity. -/
theorem CutConnected.union_dominated {S T : Set V}
    (hS : CutConnected G S)
    (hdom : ∀ v ∈ T, v ∈ S ∨ HasContact G v S) :
    CutConnected G (S ∪ T) := by
  intro R hhit hclosed
  obtain ⟨v,hv,hvR⟩ := hhit
  have hhitS : (S ∩ R).Nonempty := by
    rcases hv with hvS|hvT
    · exact ⟨v,hvS,hvR⟩
    · rcases hdom v hvT with hvS|⟨w,hw,hvw⟩
      · exact ⟨v,hvS,hvR⟩
      · exact ⟨w,hw,hclosed v ⟨Or.inr hvT,hvR⟩ w (Or.inl hw) hvw⟩
  have hSR := hS R hhitS (fun x hx y hy hxy =>
    hclosed x ⟨Or.inl hx.1,hx.2⟩ y (Or.inl hy) hxy)
  intro v hv
  rcases hv with hvS|hvT
  · exact hSR hvS
  · rcases hdom v hvT with hvS|⟨w,hw,hvw⟩
    · exact hSR hvS
    · exact hclosed w ⟨Or.inl hw,hSR hw⟩ v (Or.inr hvT) hvw.symm

end EvenHoleFreeGraphs
