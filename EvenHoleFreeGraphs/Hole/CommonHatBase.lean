module

public import EvenHoleFreeGraphs.Connectors.ConnectorParity
public import EvenHoleFreeGraphs.Connectors.CyclicBridgeTrace
public import EvenHoleFreeGraphs.Hole.BaseClique

/-! A local version of ABCHRS (Addario-Berry, Chudnovsky, Havet, Reed, Seymour, 2008) claim (5). Only the induced connector
through the antineighbourhood is needed. In particular it remains
usable after replacing a clone base, when the whole antineighbourhood
of the modified hole need not be connected. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The bases of any two distinct hats joined by a local induced
connector must coincide. This includes adjacent hats and overlapping
base edges. -/
theorem hats_same_base_of_connector {H : Set V} {x y a b c d : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hx : HatAt G H x a b) (hy : HatAt G H y c d)
    (hne : x ≠ y) (p : InducedPath G x y)
    (hM : p.interior ⊆ antineighborhood G H) :
    ({a,b} : Set V) = {c,d} := by
  classical
  have hp : 1 ≤ p.length := by
    by_contra hn
    have he : p.length=0 := by omega
    exact hne (p.vertexAt_zero.symm.trans (he ▸ p.vertexAt_last))
  obtain ⟨n,hn,f,hf,ha,hxc⟩ := exists_hat_indexing hH
    ⟨a,hx.2.1,b,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2⟩
  have hodd : n % 2 = 1 := hole_length_mod_two hG ⟨hn,f,hf,ha⟩
  have hn0 : 0 < n := by omega
  have av (i : ℕ) (hi : i < n) : arcVertex hn0 f i = f ⟨i,hi⟩ :=
    arcVertex_fin hn0 f ⟨i,hi⟩
  have av_n : arcVertex hn0 f n = f ⟨0,hn0⟩ :=
    (arcVertex_end hn0 f).trans (arcVertex_fin hn0 f ⟨0,hn0⟩)
  -- positions of the two base vertices of y on the hole
  obtain ⟨kc,hkc⟩ : c ∈ Set.range f := by rw [hf]; exact hy.2.1
  obtain ⟨kd,hkd⟩ : d ∈ Set.range f := by rw [hf]; exact hy.2.2.1
  have hcd : G.Adj (f kc) (f kd) := by rw [hkc, hkd]; exact hy.2.2.2.1
  have hconsec := (cycle_adj_indices hn kc kd).1 ((ha kc kd).1 hcd)
  have hyf : ∀ i : Fin n, G.Adj y (f i) ↔ (i = kc ∨ i = kd) := by
    intro i
    rw [hy.2.2.2.2 (f i) (by rw [← hf]; exact ⟨i,rfl⟩)]
    constructor
    · rintro (h|h)
      · exact Or.inl (f.injective (h.trans hkc.symm))
      · exact Or.inr (f.injective (h.trans hkd.symm))
    · rintro (h|h)
      · exact Or.inl (by rw [h, hkc])
      · exact Or.inr (by rw [h, hkd])
  -- the base of y is {f j, f (j+1)}, with wrap-around at n
  have hyj : ∃ j, j < n ∧ ∀ i : Fin n, G.Adj y (f i) ↔
      (i.val = j ∨ i.val = j+1 ∨ (j+1 = n ∧ i.val = 0)) := by
    have hi := kc.isLt
    have hk := kd.isLt
    rcases hconsec with h|h|⟨h1,h2⟩|⟨h1,h2⟩
    · refine ⟨kc.val, kc.isLt, fun i => ?_⟩
      have := i.isLt
      rw [hyf i]
      simp only [Fin.ext_iff]
      constructor <;> intro hh <;> omega
    · refine ⟨kd.val, kd.isLt, fun i => ?_⟩
      have := i.isLt
      rw [hyf i]
      simp only [Fin.ext_iff]
      constructor <;> intro hh <;> omega
    · refine ⟨kd.val, kd.isLt, fun i => ?_⟩
      have := i.isLt
      rw [hyf i]
      simp only [Fin.ext_iff]
      constructor <;> intro hh <;> omega
    · refine ⟨kc.val, kc.isLt, fun i => ?_⟩
      have := i.isLt
      rw [hyf i]
      simp only [Fin.ext_iff]
      constructor <;> intro hh <;> omega
  obtain ⟨j,hjn,hyj'⟩ := hyj
  -- if j ≠ 0, closing the connector through two complementary rim arcs
  -- gives two odd holes, which is impossible when n is odd
  have hj0 : j = 0 := by
    by_contra hj0
    have hj1 : 1 ≤ j := by omega
    have hxA : ∀ i, 1 ≤ i → i ≤ j →
        (G.Adj x (arcVertex hn0 f i) ↔ i = (if false then j else 1)) := by
      intro i h1 h2
      rw [av i (by omega), hxc ⟨i,(by omega)⟩]
      simp; omega
    have hyA : ∀ i, 1 ≤ i → i ≤ j →
        (G.Adj y (arcVertex hn0 f i) ↔ i = (if false then 1 else j)) := by
      intro i h1 h2
      rw [av i (by omega), hyj' ⟨i,(by omega)⟩]
      simp; omega
    have hA := connector_arc_odd hG p hp hx.1 hy.1 hM hn f hf ha
      (l := 1) (r := j) (by omega) (by omega) (by omega) false hxA hyA
    have hxB : ∀ i, j+1 ≤ i → i ≤ n →
        (G.Adj x (arcVertex hn0 f i) ↔ i = (if true then n else j+1)) := by
      intro i h1 h2
      by_cases hin : i < n
      · rw [av i hin, hxc ⟨i,hin⟩]
        simp; omega
      · have hieq : i = n := by omega
        rw [hieq, av_n, hxc ⟨0,hn0⟩]
        simp
    have hyB : ∀ i, j+1 ≤ i → i ≤ n →
        (G.Adj y (arcVertex hn0 f i) ↔ i = (if true then j+1 else n)) := by
      intro i h1 h2
      by_cases hin : i < n
      · rw [av i hin, hyj' ⟨i,hin⟩]
        simp; omega
      · have hieq : i = n := by omega
        rw [hieq, av_n, hyj' ⟨0,hn0⟩]
        simp; omega
    have hB := connector_arc_odd hG p hp hx.1 hy.1 hM hn f hf ha
      (l := j+1) (r := n) (by omega) (by omega) (by omega) true hxB hyB
    omega
  subst hj0
  -- with j = 0 the two bases have the same neighbours on the hole
  have hsame : ∀ t ∈ H, G.Adj x t ↔ G.Adj y t := by
    intro t ht
    rw [← hf] at ht
    obtain ⟨i,rfl⟩ := ht
    rw [hxc i, hyj' i]
    have := i.isLt
    constructor <;> intro hh <;> omega
  ext t
  constructor
  · intro ht
    have htH : t ∈ H := by
      rcases ht with h | h
      · rw [h]; exact hx.2.1
      · rw [h]; exact hx.2.2.1
    have hyt : G.Adj y t := (hsame t htH).1 ((hx.2.2.2.2 t htH).2 ht)
    rcases (hy.2.2.2.2 t htH).1 hyt with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro ht
    have htH : t ∈ H := by
      rcases ht with h | h
      · rw [h]; exact hy.2.1
      · rw [h]; exact hy.2.2.1
    have hxt : G.Adj x t := (hsame t htH).2 ((hy.2.2.2.2 t htH).2 ht)
    rcases (hx.2.2.2.2 t htH).1 hxt with h | h
    · exact Or.inl h
    · exact Or.inr h

omit [Fintype V] in
/-- Original claim (5), using connectedness and effectiveness only
to obtain the local connector.

Manuscript statement: `lem:bases`.
-/
theorem hat_base_unique {H : Set V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H))
    (heff : EffectiveAttachments G H) :
    ∀ a b c d, TwoBase G H a b → TwoBase G H c d →
      ({a,b} : Set V) = {c,d} := by
  intro a b c d hab hcd
  obtain ⟨x,hx⟩ := hab
  obtain ⟨y,hy⟩ := hcd
  by_cases hxy : x=y
  · subst y
    ext t
    constructor
    · intro ht
      have htH : t ∈ H := by
        rcases ht with h | h
        · exact h.symm ▸ hx.2.1
        · exact h.symm ▸ hx.2.2.1
      exact (hy.2.2.2.2 _ htH).1 ((hx.2.2.2.2 _ htH).2 ht)
    · intro ht
      have htH : t ∈ H := by
        rcases ht with h | h
        · exact h.symm ▸ hy.2.1
        · exact h.symm ▸ hy.2.2.1
      exact (hx.2.2.2.2 _ htH).1 ((hy.2.2.2.2 _ htH).2 ht)
  · have hxA : x ∈ attachments G H :=
      ⟨hx.1,a,hx.2.1,(hx.2.2.2.2 _ hx.2.1).2 (Or.inl rfl)⟩
    have hyA : y ∈ attachments G H :=
      ⟨hy.1,c,hy.2.1,(hy.2.2.2.2 _ hy.2.1).2 (Or.inl rfl)⟩
    obtain ⟨p,hp⟩ := exists_inducedPath_through hM (heff _ hxA) (heff _ hyA)
    exact hats_same_base_of_connector hG hH hx hy hxy p hp

end EvenHoleFreeGraphs
