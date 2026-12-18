module

public import EvenHoleFreeGraphs.Hole.LargeAttachments
public import EvenHoleFreeGraphs.Hole.CloneGeometry
public import EvenHoleFreeGraphs.Induction.LocalProtection

/-! ABCHRS (Addario-Berry, Chudnovsky, Havet, Reed, Seymour, 2008) 3.1(6),(7),(11). The useful-clique reduction (6) is
an application of the already verified smaller-restriction lemma.
The 1-base completeness proof reuses (3), odd contact parity and
separated hole intervals. Claim (11) then follows from (6).
The earlier claims enter as explicit hypotheses `h4`, `h5` and `h7`, each
stated in its precise form. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The hole form of the common protecting-set restriction. -/
theorem no_safe_replacement_hole {H Q : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hQ : IsHole G Q)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (hproper : (H \ Q).Nonempty)
    (hcover : ∀ v ∈ attachments G H, v ∉ antineighborhood G Q)
    (hnd : (antineighborhood G H ∩ antineighborhood G Q).Nonempty) :
    False :=
  no_safe_protecting_set hG hsmall (Or.inl hQ) hbad hproper hcover hnd

/-- Original claim (6), with domination expressed by exclusion
from the antineighbourhood. The protecting clique need not lie
inside H. -/
theorem no_useful_clique {H Q : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (hQ : G.IsClique Q) (hcard : Q.ncard ≤ 2)
    (hcover : Disjoint (attachments G H) (antineighborhood G Q))
    (hnd : (antineighborhood G H ∩ antineighborhood G Q).Nonempty) : False := by
  classical
  have hproper : (H \ Q).Nonempty := by
    by_contra h
    have hsub : H ⊆ Q := by
      intro x hx
      by_contra hxQ
      exact h ⟨x,hx,hxQ⟩
    have hle := Set.ncard_le_ncard hsub
    obtain ⟨n,hn,f,hf,_⟩ := hH
    rw [← hf,indexed_hole_card] at hle
    omega
  exact no_safe_protecting_set hG hsmall (Or.inr ⟨hQ,hcard⟩)
    hbad hproper (fun v hv => Set.disjoint_left.mp hcover hv) hnd

omit [Fintype V] in
/-- A clone sees its base and every neighbour of its base on H. -/
theorem CloneAt.sees_base_and_neighbors {H : Set V} {c a h : V}
    (hc : CloneAt G H c a) (hH : IsHole G H) (hh : h ∈ H)
    (hcase : h = a ∨ G.Adj a h) : G.Adj c h := by
  obtain ⟨n,hn,f,hf,ha,hz,hcl⟩ := clone_indexing hH hc
  rw [← hf] at hh
  obtain ⟨i,hi⟩ := hh
  rw [← hi]
  apply (hcl i).2
  rcases hcase with h | h
  · have he := congrArg Fin.val (f.injective (hi.trans (h.trans hz.symm)))
    exact Or.inl he
  · have hadj : G.Adj (f ⟨0,by omega⟩) (f i) := by rw [hz,hi]; exact h
    have he := (cycle_adj_indices hn _ i).1 ((ha _ _).1 hadj)
    change 0+1=i.val ∨ i.val+1=0 ∨
      (0=0 ∧ i.val+1=n) ∨ (i.val=0 ∧ 0+1=n) at he
    omega

/-- A leaf's singleton trace and the odd trace of a large attachment
must intersect, so the large attachment sees the leaf base. -/
theorem leaf_base_sees_large {H : Set V} {x h b : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H)
    (hx : LeafAt G H x h) (hbA : b ∈ attachments G H) (hb3 : 3 ≤ (supportIn G H b).ncard) : G.Adj b h := by
  classical
  by_contra hno
  have hxh : G.Adj x h := (hx.2.2 h hx.2.1).2 rfl
  have hxA : x ∈ attachments G H := ⟨hx.1,h,hx.2.1,hxh⟩
  have hne : x≠b := fun he => hno (he ▸ hxh)
  obtain ⟨P,hPM⟩ := exists_inducedPath_through hM (heff _ hxA) (heff _ hbA)
  have hp : 1 ≤ P.length := by
    by_contra hn
    have he : P.length=0 := by omega
    exact hne (P.vertexAt_zero.symm.trans (he ▸ P.vertexAt_last))
  have hsingle : supportIn G H x = ({h} : Set V) := by
    ext z
    constructor
    · intro hz
      exact (hx.2.2 z hz.2).1 hz.1
    · intro hz
      have he : z=h := hz
      exact he.symm ▸ (show h ∈ supportIn G H x from ⟨hxh,hx.2.1⟩)
  have hcard : 3 ≤ (supportIn G H x ∪ supportIn G H b).ncard :=
    hb3.trans (Set.ncard_le_ncard (by
      intro z hz
      exact Or.inr hz))
  have hpb := contact_card_odd hG hH hbA.1 hb3
  have hpx : (supportIn G H x).ncard%2=1 := by
    rw [hsingle,Set.ncard_singleton]
  obtain ⟨z,hz,hxz,hbz⟩ := rim_contacts_intersect_of_equal_parity
    hG hH P hp hx.1 hbA.1 hPM hcard (hpx.trans hpb.symm)
  exact hno (((hx.2.2 z hz).1 hxz) ▸ hbz)

omit [Fintype V] in
/-- A clone has a unique base. Its contact set is a two-edge path
x1-h-z1; the second clone at r forces r to be a middle vertex of the
same path, and the only middle vertex is h. -/
theorem CloneAt.base_unique {H : Set V} {x h r : V}
    (hx : CloneAt G H x h) (hr : CloneAt G H x r) (hrh : r ≠ h) : False := by
  obtain ⟨_, hhH, x1, hx1H, z1, hz1H, _, hx1h, hhz1, hnx1z1, hall⟩ := hx
  obtain ⟨_, hrH, x2, hx2H, z2, hz2H, hx2z2, hx2r, hrz2, _, hall2⟩ := hr
  have hxh : G.Adj x h := (hall h hhH).2 (Or.inr (Or.inl rfl))
  have hxx1 : G.Adj x x1 := (hall x1 hx1H).2 (Or.inl rfl)
  have hxz1 : G.Adj x z1 := (hall z1 hz1H).2 (Or.inr (Or.inr rfl))
  have hxr : G.Adj x r := (hall2 r hrH).2 (Or.inr (Or.inl rfl))
  have hxx2 : G.Adj x x2 := (hall2 x2 hx2H).2 (Or.inl rfl)
  have hxz2 : G.Adj x z2 := (hall2 z2 hz2H).2 (Or.inr (Or.inr rfl))
  have hr1 : r = x1 ∨ r = z1 := by
    rcases (hall r hrH).1 hxr with e | e | e
    · exact Or.inl e
    · exact absurd e hrh
    · exact Or.inr e
  have hh2 : h = x2 ∨ h = z2 := by
    rcases (hall2 h hhH).1 hxh with e | e | e
    · exact Or.inl e
    · exact absurd e.symm hrh
    · exact Or.inr e
  -- q is a contact of x distinct from h and r, adjacent to r: impossible.
  have key (q : V) (hq : q ∈ H) (hqadj : G.Adj x q) (hqh : q ≠ h) (hqr : q ≠ r)
      (hqrAdj : G.Adj q r) : False := by
    rcases (hall q hq).1 hqadj with e | e | e
    · rcases hr1 with f | f
      · exact hqr (e.trans f.symm)
      · exact hnx1z1 (by rw [← e, ← f]; exact hqrAdj)
    · exact hqh e
    · rcases hr1 with f | f
      · exact hnx1z1 (by rw [← e, ← f]; exact hqrAdj.symm)
      · exact hqr (e.trans f.symm)
  rcases hh2 with e | e
  · -- h = x2, so the other contact of x at r is z2
    exact key z2 hz2H hxz2 (fun f => hx2z2 (e.symm.trans f.symm))
      (G.ne_of_adj hrz2).symm hrz2.symm
  · -- h = z2, so the other contact of x at r is x2
    exact key x2 hx2H hxx2 (fun f => hx2z2 (f.trans e))
      (G.ne_of_adj hx2r) hx2r

omit [Fintype V] in
/-- Local copy of `CloneAt.contact_card` (BaseClique imports this file,
so the original is not in scope here). A clone has exactly three contacts. -/
theorem CloneAt.contact_card_local {H : Set V} {c a : V}
    (hc : CloneAt G H c a) : (supportIn G H c).ncard = 3 := by
  obtain ⟨_,ha,x,hx,z,hz,hxz,hxa,haz,_,he⟩ := hc
  have hS : supportIn G H c = ({x,a,z} : Set V) := by
    ext t
    constructor
    · intro ht
      exact (he t ht.2).1 ht.1
    · rintro (h | h | h)
      · rw [h]; exact ⟨(he x hx).2 (Or.inl rfl),hx⟩
      · rw [h]; exact ⟨(he a ha).2 (Or.inr (Or.inl rfl)),ha⟩
      · rw [h]; exact ⟨(he z hz).2 (Or.inr (Or.inr rfl)),hz⟩
  rw [hS]
  exact Set.ncard_eq_three.mpr ⟨x,a,z,hxa.ne,hxz,haz.ne,rfl⟩

/-- A large attachment `b` is adjacent to the base `h` of a clone `x` at `h`. -/
theorem clone_base_sees_large {H : Set V} {x h b : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H)
    (hx : CloneAt G H x h) (hbA : b ∈ attachments G H)
    (hb3 : 3 ≤ (supportIn G H b).ncard) : G.Adj b h := by
  classical
  by_contra hno
  have hbH : b ∉ H := hbA.1
  have hxh : G.Adj x h := hx.sees_base_and_neighbors hH hx.2.1 (Or.inl rfl)
  have hbx : b ≠ x := fun e => hno (by rw [e]; exact hxh)
  -- Clone-neighbour rule: a contact r ≠ h of x is adjacent to h.
  have rim_adj : ∀ w, w ∈ H → G.Adj x w → w ≠ h → G.Adj w h := by
    intro w hw hadj hwh
    obtain ⟨_, _, x1, hx1H, z1, hz1H, _, hx1h, hhz1, _, hall⟩ := hx
    rcases (hall w hw).1 hadj with e | e | e
    · rw [e]; exact hx1h
    · exact absurd e hwh
    · rw [e]; exact hhz1.symm
  -- b and x are nonadjacent: otherwise H' = insert x (H \ {h}) is a hole
  -- and b's contact count gains exactly x, flipping its parity.
  have hxS : x ∉ supportIn G H b := fun hm => hx.1 hm.2
  have hbx' : ¬ G.Adj b x := by
    intro hbxadj
    have hH' := clone_replacement_hole hH hx
    have hnew : supportIn G (insert x (H \ {h})) b = insert x (supportIn G H b) := by
      ext w
      constructor
      · rintro ⟨hwadj, hwH'⟩
        rcases hwH' with e | ⟨hwH, hwh⟩
        · exact Or.inl e
        · exact Or.inr ⟨hwadj, hwH⟩
      · rintro (e | ⟨hwadj, hwH⟩)
        · rw [e]; exact ⟨hbxadj, Or.inl rfl⟩
        · exact ⟨hwadj, Or.inr ⟨hwH, fun e => hno (e ▸ hwadj)⟩⟩
    have hnew_card : (supportIn G (insert x (H \ {h})) b).ncard
        = (supportIn G H b).ncard + 1 := by
      rw [hnew, Set.ncard_insert_of_notMem hxS]
    have hnot : b ∉ insert x (H \ {h}) := by
      intro hm
      rcases hm with e | ⟨hbH', _⟩
      · exact hbx e
      · exact hbH hbH'
    have hodd := contact_card_odd hG hH' hnot (by omega)
    have hpb := contact_card_odd hG hH hbH hb3
    omega
  have hxA : x ∈ attachments G H := ⟨hx.1, h, hx.2.1, hxh⟩
  obtain ⟨P, hPM⟩ := exists_inducedPath_through hM (heff _ hxA) (heff _ hbA)
  have hp : 1 ≤ P.length := by
    by_contra hn
    have he : P.length = 0 := by omega
    exact hbx (P.vertexAt_zero.symm.trans (he ▸ P.vertexAt_last)).symm
  have hxS3 : 3 ≤ (supportIn G H x).ncard := le_of_eq (CloneAt.contact_card_local hx).symm
  have hpar : (supportIn G H x).ncard % 2 = (supportIn G H b).ncard % 2 := by
    have hodd := contact_card_odd hG hH hbH hb3
    rw [CloneAt.contact_card_local hx]
    omega
  have hcard : 3 ≤ (supportIn G H x ∪ supportIn G H b).ncard :=
    hxS3.trans (Set.ncard_le_ncard Set.subset_union_left)
  obtain ⟨r, hrH, hxr, hbr⟩ :=
    rim_contacts_intersect_of_equal_parity hG hH P hp hx.1 hbH hPM hcard hpar
  have hrh : r ≠ h := fun e => hno (e ▸ hbr)
  rcases large_shared_contact_clone hG hH hM heff hxA hbA (hbx.symm)
      (fun a => hbx' a.symm) hxS3 hb3 hrH hxr hbr with hc | hc
  · exact CloneAt.base_unique hx hc hrh
  · exact hno (hc.sees_base_and_neighbors hH hx.2.1 (Or.inr (rim_adj r hrH hxr hrh)))

/-- Base visibility is a direct consequence of contact-trace parity,
independent of the clique geometry of the bases. A singleton trace
must meet every large odd trace; the interior of a clone's
three-contact block must likewise meet every large trace.

Manuscript statement: `lem:bases`.
-/
theorem oneBase_sees_large {H : Set V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H)
    {h b : V} (hh : OneBase G H h) (hb : b ∈ originalK G H) : G.Adj b h := by
  have hbA := originalK_attachment hb
  have hb3 := originalK_card hb
  obtain ⟨x,hx⟩ := hh
  rcases hx with hx|hx
  · exact leaf_base_sees_large hG hH hM heff hx hbA hb3
  · exact clone_base_sees_large hG hH hM heff hx hbA hb3

omit [Fintype V] in
/-- Every 1-base lies on the hole. -/
theorem oneBase_mem_hole {H : Set V} {h : V} (hh : OneBase G H h) : h ∈ H := by
  obtain ⟨x,hx⟩ := hh
  exact hx.elim (fun h => h.2.1) (fun h => h.2.1)

/-- Claim (4) and triangle-freeness of H bound the number of 1-bases.

Manuscript statement: `lem:bases`.
-/
theorem oneBase_card_le_two {H : Set V} (hH : IsHole G H)
    (h4 : G.IsClique {h | OneBase G H h}) :
    ({h | OneBase G H h} : Set V).ncard ≤ 2 := by
  by_contra h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := exists_three_of_ncard
    (S := {h | OneBase G H h}) (by omega)
  exact hole_no_triangle hH (oneBase_mem_hole hx) (oneBase_mem_hole hy)
    (oneBase_mem_hole hz) (h4 hx hy hxy) (h4 hy hz hyz) (h4 hz hx hxz.symm)

/-- When the one-base clique is nonempty, it dominates all leaves,
and large attachments. Consequently some hat must miss
every one-base; otherwise this clique would be a useful protection.
This is the common mathematical content of the one-base case of (10)
and the whole of (11). -/
theorem exists_hat_missing_oneBases {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (h4 : G.IsClique {h | OneBase G H h})
    (h7 : ∀ h, OneBase G H h → ∀ b ∈ originalK G H, G.Adj b h)
    (hbase : ∃ h, OneBase G H h) :
    ∃ v ∈ originalY G H, v ∈ antineighborhood G {h | OneBase G H h} := by
  classical
  by_contra hno
  obtain ⟨h,hh⟩ := hbase
  apply no_useful_clique hG hsmall hH hbad h4 (oneBase_card_le_two hH h4)
  · apply Set.disjoint_left.mpr
    intro v hv ha
    rcases attachment_classification_of_evenHoleFree hG hH hv with (hv | hv) | hv
    · obtain ⟨x,hx⟩ := hv
      exact ha.2 x ⟨v,Or.inl hx⟩ ((hx.2.2 x hx.2.1).2 rfl)
    · exact hno ⟨v,hv,ha⟩
    · exact ha.2 h hh (h7 h hh v hv)
  · obtain ⟨m,hm⟩ := hnd
    exact ⟨m,hm,⟨fun h => hm.1 (oneBase_mem_hole h),
      fun h hh => hm.2 h (oneBase_mem_hole hh)⟩⟩

/-- The exact witness needed by the clone and pyramid replacement
arguments. No uniqueness of the hat base is required for this selection.

Manuscript proof: `lem:bases`.
-/
theorem exists_hat_disjoint_oneBases {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (h4 : G.IsClique {h | OneBase G H h})
    (h7 : ∀ h, OneBase G H h → ∀ b ∈ originalK G H, G.Adj b h)
    (hbase : ∃ h, OneBase G H h) :
    ∃ x s t, HatAt G H x s t ∧ ¬ OneBase G H s ∧ ¬ OneBase G H t := by
  obtain ⟨x,⟨s,t,hhat⟩,hx⟩ :=
    exists_hat_missing_oneBases hG hsmall hH hnd hbad h4 h7 hbase
  refine ⟨x,s,t,hhat,?_,?_⟩
  · intro hs
    exact hx.2 s hs ((hhat.2.2.2.2 s hhat.2.1).2 (Or.inl rfl))
  · intro ht
    exact hx.2 t ht ((hhat.2.2.2.2 t hhat.2.2.1).2 (Or.inr rfl))

/-- Original claim (11). If a hat endpoint were a 1-base,
the clique of all 1-bases would dominate every attachment,
contradicting claim (6).

Manuscript statement: `lem:bases`.
-/
theorem hat_base_not_oneBase {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (h4 : G.IsClique {h | OneBase G H h})
    (h5 : ∀ x y s t, TwoBase G H x y → TwoBase G H s t →
      ({x,y} : Set V) = {s,t})
    (h7 : ∀ h, OneBase G H h → ∀ b ∈ originalK G H, G.Adj b h)
    {x y : V} (hxy : TwoBase G H x y) : ¬ OneBase G H x ∧ ¬ OneBase G H y := by
  classical
  have no_endpoint (h : V) (hh : h ∈ ({x,y} : Set V))
      (hbase : OneBase G H h) : False := by
    obtain ⟨v,⟨s,t,hhat⟩,hv⟩ :=
      exists_hat_missing_oneBases hG hsmall hH hnd hbad h4 h7 ⟨h,hbase⟩
    have he := h5 x y s t hxy ⟨v,hhat⟩
    have hh' : h ∈ ({s,t} : Set V) := he ▸ hh
    exact hv.2 h hbase ((hhat.2.2.2.2 h (oneBase_mem_hole hbase)).2 hh')
  exact ⟨no_endpoint x (Or.inl rfl),no_endpoint y (Or.inr rfl)⟩

end EvenHoleFreeGraphs
