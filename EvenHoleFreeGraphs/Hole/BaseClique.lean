module

public import EvenHoleFreeGraphs.Hole.BaseIncidence

/-! Claim (4) of ABCHRS (Addario-Berry, Chudnovsky, Havet, Reed, Seymour, 2008)
3.1, printed p. 7.
A base representative is the base itself when it has a leaf,
or the clone when it has a clone. The two hole arcs are shared
by all three combinations of leaf/clone witnesses. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- For a clone `c` at `a` and a hole vertex `t`, `c` sees `t` iff `t = a` or `t` is adjacent to `a`. -/
theorem CloneAt.contact_iff {H : Set V} {c a t : V}
    (hc : CloneAt G H c a) (hH : IsHole G H) (ht : t ∈ H) :
    G.Adj c t ↔ t = a ∨ G.Adj a t := by
  constructor
  · intro h
    obtain ⟨_,_,x,_,z,_,_,hxa,haz,_,he⟩ := hc
    rcases (he t ht).1 h with h | h | h
    · exact Or.inr (h.symm ▸ hxa.symm)
    · exact Or.inl h
    · exact Or.inr (h.symm ▸ haz)
  · exact hc.sees_base_and_neighbors hH ht

omit [Fintype V] in
/-- Two distinct leaf bases are adjacent. Otherwise the two
rim arcs close the same clean connector with opposite parities. -/
theorem leaf_bases_adjacent {H : Set V} {a b x y : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H)
    (hx : LeafAt G H x a) (hy : LeafAt G H y b) (hne : a ≠ b) :
    G.Adj a b := by
  classical
  by_contra hno
  have hxa := (hx.2.2 a hx.2.1).2 rfl
  have hyb := (hy.2.2 b hy.2.1).2 rfl
  have hxy : x ≠ y := by
    intro he
    exact hne ((hy.2.2 a hx.2.1).1 (he ▸ hxa))
  have hxA : x ∈ attachments G H := ⟨hx.1,a,hx.2.1,hxa⟩
  have hyA : y ∈ attachments G H := ⟨hy.1,b,hy.2.1,hyb⟩
  obtain ⟨P,hPM⟩ := exists_inducedPath_through hM (heff _ hxA) (heff _ hyA)
  have hp : 1 ≤ P.length := by
    by_contra hn
    have he : P.length=0 := by omega
    exact hxy (P.vertexAt_zero.symm.trans (he ▸ P.vertexAt_last))
  obtain ⟨n,hn,f,hf,ha⟩ := hH
  have haH := hx.2.1
  have hbH := hy.2.1
  rw [← hf] at haH hbH
  obtain ⟨i,hi⟩ := haH
  obtain ⟨j,hj⟩ := hbH
  let g := rotateEmbedding f i
  have hg := (rotateEmbedding_range f i).trans hf
  have hga : ∀ u v, G.Adj (g u) (g v) ↔ (SimpleGraph.cycleGraph n).Adj u v :=
    fun u v => (ha _ _).trans (rotateIndex_adj hn i u v)
  let z : Fin n := ⟨0,by omega⟩
  have hz : g z=a := by
    change f (rotateIndex i z)=a
    rw [show z=(⟨0,by omega⟩ : Fin n) from rfl,rotateIndex_zero]
    exact hi
  obtain ⟨k,hk⟩ := rotateIndex_surjective i j
  have hkb : g k=b := by
    change f (rotateIndex i k)=b
    rw [hk]
    exact hj
  have hklt := k.isLt
  have hk0 : 0 < k.val := by
    by_contra h
    have he : k=z := Fin.ext (by change k.val=0; omega)
    exact hne (hz.symm.trans ((congrArg g he.symm).trans hkb))
  have hk2 : 2 ≤ k.val := by
    by_contra h
    have hadj := (hga z k).2 ((cycle_adj_indices hn z k).2
      (Or.inl (show z.val+1=k.val by change 0+1=k.val; omega)))
    rw [hz,hkb] at hadj
    exact hno hadj
  have hkn : k.val+2 ≤ n := by
    by_contra h
    have hadj := (hga z k).2 ((cycle_adj_indices hn z k).2
      (Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩))))
    rw [hz,hkb] at hadj
    exact hno hadj
  let v := arcVertex (by omega : 0 < n) g
  have hvH (q : ℕ) : v q ∈ H := by
    rw [← hg]
    exact ⟨arcIndex (by omega) q,rfl⟩
  have hxc (q : ℕ) (hq : q ≤ n) : G.Adj x (v q) ↔ q=0 ∨ q=n := by
    rw [hx.2.2 _ (hvH q),← hz]
    change g (arcIndex (by omega) q)=g z ↔ _
    constructor
    · intro h
      have he := congrArg Fin.val (g.injective h)
      change (arcIndex (by omega : 0 < n) q).val=0 at he
      rw [arcIndex_val] at he
      split at he <;> omega
    · intro h
      apply congrArg g
      apply Fin.ext
      change (arcIndex (by omega : 0 < n) q).val=0
      rw [arcIndex_val]
      split <;> omega
  have hyc (q : ℕ) (hq : q ≤ n) : G.Adj y (v q) ↔ q=k.val := by
    rw [hy.2.2 _ (hvH q),← hkb]
    change g (arcIndex (by omega) q)=g k ↔ _
    constructor
    · intro h
      have he := congrArg Fin.val (g.injective h)
      rw [arcIndex_val] at he
      split at he <;> omega
    · intro h
      apply congrArg g
      apply Fin.ext
      rw [arcIndex_val]
      split <;> omega
  have h₁ := connector_arc_odd hG P hp hx.1 hy.1 hPM hn g hg hga
    (l:=0) (r:=k.val) (by omega) (by omega) (by omega) false
    (by intro q hq hq'; rw [hxc q (by omega)]; simp ; omega)
    (by intro q hq hq'; rw [hyc q (by omega)]; simp)
  have h₂ := connector_arc_odd hG P hp hx.1 hy.1 hPM hn g hg hga
    (l:=k.val) (r:=n) (by omega) le_rfl (by omega) true
    (by intro q hq hq'; rw [hxc q hq']; simp ; omega)
    (by intro q hq hq'; rw [hyc q hq']; simp)
  have hnodd := hole_length_mod_two hG (show IsHoleOfLength G n H from ⟨hn,g,hg,hga⟩)
  omega

/-- One-base geometry follows from base visibility of large attachments
and the two-singleton boundary case of rim parity.

Manuscript statement: `lem:bases`.
-/
theorem oneBase_clique {H : Set V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H) :
    G.IsClique {h | OneBase G H h} := by
  classical
  intro a ha b hb hne
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  -- If one witness is a clone, the other base is visible to it.
  -- Only the two-leaf case requires the separate two-arc argument.
  rcases hx with hx|hx
  · rcases hy with hy|hy
    · exact leaf_bases_adjacent hG hH hM heff hx hy hne
    · have hadj := oneBase_sees_large hG hH hM heff
        (show OneBase G H a from ⟨x,Or.inl hx⟩)
        (originalC_subset_originalK (show y ∈ originalC G H from ⟨b,hy⟩))
      exact (((hy.contact_iff hH hx.2.1).1 hadj).resolve_left hne).symm
  · have hadj := oneBase_sees_large hG hH hM heff
      (show OneBase G H b from ⟨y,hy⟩)
      (originalC_subset_originalK (show x ∈ originalC G H from ⟨a,hx⟩))
    have hbH := hy.elim (fun h => h.2.1) (fun h => h.2.1)
    exact ((hx.contact_iff hH hbH).1 hadj).resolve_left hne.symm

end EvenHoleFreeGraphs
