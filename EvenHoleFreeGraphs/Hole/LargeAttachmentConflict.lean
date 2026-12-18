module

public import EvenHoleFreeGraphs.Hole.CloneDetour
public import EvenHoleFreeGraphs.Hole.LargeAttachmentSectors

/-! Large-attachment cliqueness: nonadjacent clones with adjacent
bases are excluded by a parity detour; a nonclone conflicting with a
clone gives a replacement protector using a rim sector. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A nonedge between the two internally complete attachment
classes supplies a conflicting B-C pair. -/
theorem exists_conflicting_pair {H : Set V}
    (hB : G.IsClique (originalB G H)) (hC : G.IsClique (originalC G H))
    (hn : ¬ G.IsClique (originalK G H)) :
    ∃ b ∈ originalB G H, ∃ c ∈ originalC G H, b ≠ c ∧ ¬ G.Adj b c := by
  classical
  by_contra h
  apply hn
  intro x hx y hy hne
  rw [originalK_eq_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hB hx hy hne
  · by_contra hno
    exact h ⟨x,hx,y,hy,hne,hno⟩
  · by_contra hno
    exact h ⟨y,hy,x,hx,hne.symm,fun h' => hno h'.symm⟩
  · exact hC hx hy hne

omit [Fintype V] in
/-- A nonclone whose three rim contacts consist of an edge and the
isolated base `a` of a clone forces `a` to be the unique 1-base.
Any other 1-base must see `a` by cliqueness of the 1-bases and must
be seen by the nonclone by completeness to the large attachments. -/
theorem unique_oneBase_of_pyramid {H : Set V} {b c a u v : V}
    (hc : CloneAt G H c a) (hb : b ∈ originalB G H)
    (h4 : G.IsClique {h | OneBase G H h})
    (h7 : ∀ h, OneBase G H h → ∀ w ∈ originalK G H, G.Adj w h)
    (hu : ¬ G.Adj u a) (hv : ¬ G.Adj v a)
    (hcontact : ∀ w ∈ H, G.Adj b w ↔ w=u ∨ w=v ∨ w=a) :
    ∀ h, OneBase G H h → h=a := by
  intro h hh
  by_contra hn
  have ha : OneBase G H a := ⟨c,Or.inr hc⟩
  have hha := h4 hh ha hn
  have hbh := h7 h hh b hb.1
  rcases (hcontact h (oneBase_mem_hole hh)).1 hbh with he | he | he
  · exact hu (he ▸ hha)
  · exact hv (he ▸ hha)
  · exact hn he

omit [Fintype V] in
/-- Choose a shortest hat connector to a conflicting clone pair;
the avoided clone gives the one-edge detour. -/
theorem clone_clique_of_detour {H : Set V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H)
    (h4 : G.IsClique {h | OneBase G H h})
    {x s t : V} (hx : HatAt G H x s t)
    (hs : ¬ OneBase G H s) (ht : ¬ OneBase G H t) :
    G.IsClique (originalC G H) := by
  classical
  intro c hc d hd hcd
  by_contra hn
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hd
  have haBase : OneBase G H a := ⟨c,Or.inr ha⟩
  have hbBase : OneBase G H b := ⟨d,Or.inr hb⟩
  have habne : a ≠ b := by
    intro he
    subst b
    exact hn (clones_adjacent_same_base hG hH ha hb hcd)
  have hab := h4 haBase hbBase habne
  have hsa : s ≠ a := fun he => hs (he.symm ▸ haBase)
  have hta : t ≠ a := fun he => ht (he.symm ▸ haBase)
  have hsb : s ≠ b := fun he => hs (he.symm ▸ hbBase)
  have htb : t ≠ b := fun he => ht (he.symm ▸ hbBase)
  have hxa : ¬ G.Adj x a := by
    intro hadj
    rcases (hx.2.2.2.2 _ ha.2.1).1 hadj with h | h
    · exact hsa h.symm
    · exact hta h.symm
  have hxb : ¬ G.Adj x b := by
    intro hadj
    rcases (hx.2.2.2.2 _ hb.2.1).1 hadj with h | h
    · exact hsb h.symm
    · exact htb h.symm
  have hca := ha.sees_base_and_neighbors hH ha.2.1 (Or.inl rfl)
  have hda := hb.sees_base_and_neighbors hH ha.2.1 (Or.inr hab.symm)
  have hxc : x ≠ c := fun he => hxa (he.symm ▸ hca)
  have hxd : x ≠ d := fun he => hxa (he.symm ▸ hda)
  have hxA : x ∈ attachments G H :=
    ⟨hx.1,s,hx.2.1,(hx.2.2.2.2 _ hx.2.1).2 (Or.inl rfl)⟩
  have hcA := ha.attachment hH
  have hdA := hb.attachment hH
  obtain ⟨p,hp⟩ := exists_inducedPath_through hM (heff x hxA) (heff c hcA)
  rcases connector_switch hG hx.1 hcA hdA hxc hxd hcd hn
      ha.2.1 hca hda hxa p hp with h | h
  · obtain ⟨q,hnxd,hq⟩ := h
    exact clone_conflict_detour_impossible hG hH hx hb ha hab.symm hcd.symm
      (fun h => hn h.symm) hxd hxc hsb htb hsa hta hnxd q hq
  · obtain ⟨q,hnxc,hq⟩ := h
    exact clone_conflict_detour_impossible hG hH hx ha hb hab hcd hn
      hxc hxd hsa hta hsb htb hnxc q hq


/-- The large attachments form a clique: exclude nonadjacent clones
by a parity detour, and a remaining clone–nonclone conflict by
replacement protection. -/
theorem large_clique_of_sector_and_detour {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hH : IsHole G H)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H)
    (hB : G.IsClique (originalB G H))
    (h4 : G.IsClique {h | OneBase G H h})
    (h5 : ∀ x y s t, TwoBase G H x y → TwoBase G H s t →
      ({x,y} : Set V) = {s,t})
    (h7 : ∀ h, OneBase G H h → ∀ v ∈ originalK G H, G.Adj v h)
    (hhat : (∃ h, OneBase G H h) →
      ∃ x s t, HatAt G H x s t ∧ ¬ OneBase G H s ∧ ¬ OneBase G H t) :
    G.IsClique (originalK G H) := by
  classical
  by_contra hn
  have hC : G.IsClique (originalC G H) := by
    by_cases hbase : ∃ h, OneBase G H h
    · obtain ⟨x,s,t,hx,hs,ht⟩ := hhat hbase
      exact clone_clique_of_detour hG hH hM heff h4 hx hs ht
    · intro c hc d hd hne
      obtain ⟨a,ha⟩ := hc
      exact False.elim (hbase ⟨a,c,Or.inr ha⟩)
  obtain ⟨b,hb,c,hc,hbc,hno⟩ := exists_conflicting_pair hB hC hn
  obtain ⟨a,hca⟩ := hc
  have haBase : OneBase G H a := ⟨c,Or.inr hca⟩
  have hbA := originalB_attachment hb
  have hba := h7 a haBase b hb.1
  obtain ⟨u,hu,v,hv,hua,hva,huv,hcontacts⟩ :=
    clone_nonedge_contact_pair hG hH hbA.1 (originalB_card hb) hca hbc hno hba
  -- A nonclone's remaining contact is isolated from the contact edge.
  have huna : ¬ G.Adj u a := by
    intro h
    apply originalB_not_path_triple hH hb huv.symm h hva
    intro w hw
    rcases (hcontacts w hw.2).1 hw.1 with he|he|he
    · exact Or.inr (Or.inl he)
    · exact Or.inl he
    · exact Or.inr (Or.inr he)
  have hvna : ¬ G.Adj v a := by
    intro h
    apply originalB_not_path_triple hH hb huv h hua
    intro w hw
    exact (hcontacts w hw.2).1 hw.1
  have hunique := unique_oneBase_of_pyramid hca hb h4 h7 huna hvna hcontacts
  obtain ⟨x,s,t,hx,hs,ht⟩ := hhat ⟨a,haBase⟩
  -- A sector containing a and one hat contact dominates all
  -- attachments. No need to identify the hat edge with uv.
  obtain ⟨Q,hQ,hproper,hsub,haQ,hsQ⟩ :=
    pyramid_conflict_protecting_sector hH hca hbA.1 hu hv hx.2.1
      hua hva huv (fun h => huna h.symm) (fun h => hvna h.symm) hcontacts
  have hcover (w : V) (hw : w ∈ attachments G H) :
      w ∉ antineighborhood G Q := by
    intro hnq
    rcases (attachment_classification_of_evenHoleFree hG hH) hw with (hwX|hwY)|hwK
    · obtain ⟨a',hleaf⟩ := hwX
      have he := hunique a' ⟨w,Or.inl hleaf⟩
      exact hnq.2 a haQ ((hleaf.2.2 a hca.2.1).2 he.symm)
    · obtain ⟨u',v',hhat'⟩ := hwY
      have he := h5 u' v' s t ⟨w,hhat'⟩ ⟨x,hx⟩
      have hmem : s ∈ ({u',v'} : Set V) := by
        rw [he]
        exact Or.inl rfl
      exact hnq.2 s hsQ ((hhat'.2.2.2.2 s hx.2.1).2 hmem)
    · exact hnq.2 a haQ (h7 a haBase w hwK)
  obtain ⟨m,hm,hcm⟩ := heff c (hca.attachment hH)
  have hmb : ¬ G.Adj m b := by
    intro h
    exact squareFree_of_evenHoleFree hG a b m c
      (fun he => hm.1 (he ▸ hca.2.1)) hbc
      hba.symm h.symm hcm.symm
      (hca.sees_base_and_neighbors hH hca.2.1 (Or.inl rfl))
      (fun ha => hm.2 a hca.2.1 ha.symm) hno
  have hmbne : m ≠ b := fun he => hm.2 a hca.2.1 (he.symm ▸ hba)
  have hmQ : m ∈ antineighborhood G Q := by
    constructor
    · intro h
      rcases hsub h with he|he
      · exact hmbne he
      · exact hm.1 he
    · intro w hw h
      rcases hsub hw with he|he
      · exact hmb (he ▸ h)
      · exact hm.2 w he h
  exact no_safe_replacement_hole hG hsmall hQ hbad hproper hcover ⟨m,hm,hmQ⟩

end EvenHoleFreeGraphs
