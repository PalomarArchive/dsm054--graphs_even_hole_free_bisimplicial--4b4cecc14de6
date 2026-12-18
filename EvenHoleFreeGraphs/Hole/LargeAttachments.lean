module

public import EvenHoleFreeGraphs.Hole.AttachmentArcs
public import EvenHoleFreeGraphs.Connectors.CyclicBridgeTrace

/-! ABCHRS (Addario-Berry, Chudnovsky, Havet, Reed, Seymour, 2008) 3.1(2),
using the two separated arcs criterion.
Normalize the outer arc to [0,p], with b2 at both ends and a b1
contact inside. The other arc has length at least three. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Two distinct nonadjacent attachments, each with at least three
contacts in the hole, sharing a contact h, give a clone at h for one of
them. If an attachment misses the far arc [2,n-2], its contacts are
exactly the three rim vertices at h, so it is a clone at h. If both
reach the far arc, the two-arcs obstruction with the singleton arc {0}
applies.

Manuscript statement: `lem:shared-rim`.
-/
theorem large_shared_contact_clone {H : Set V} {b c h : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H)
    (hb : b ∈ attachments G H) (hc : c ∈ attachments G H)
    (hne : b ≠ c) (hno : ¬ G.Adj b c)
    (hbS : 3 ≤ (supportIn G H b).ncard) (hcS : 3 ≤ (supportIn G H c).ncard)
    (hh : h ∈ H) (hbh : G.Adj b h) (hch : G.Adj c h) :
    CloneAt G H b h ∨ CloneAt G H c h := by
  classical
  obtain ⟨n,hn,f,hf,hfa⟩ := hH
  have hn5 : 5 ≤ n := by
    have := hole_length_mod_two hG (show IsHoleOfLength G n H from ⟨hn,f,hf,hfa⟩)
    omega
  rw [← hf] at hh
  obtain ⟨i,hi⟩ := hh
  let g := rotateEmbedding f i
  have hg := (rotateEmbedding_range f i).trans hf
  have hga : ∀ s t, G.Adj (g s) (g t) ↔ (SimpleGraph.cycleGraph n).Adj s t :=
    fun s t => (hfa _ _).trans (rotateIndex_adj hn i s t)
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  let t : Fin n := ⟨n-1,by omega⟩
  have hz : g z = h := by
    change f (rotateIndex i z) = h
    rw [show z=(⟨0,by omega⟩ : Fin n) from rfl,rotateIndex_zero]
    exact hi
  have ht0 : G.Adj (g t) (g z) := (hga _ _).2
    ((cycle_adj_indices hn t z).2 (Or.inr (Or.inr (Or.inr ⟨rfl,by change n-1+1=n; omega⟩))))
  have h01 : G.Adj (g z) (g o) :=
    (hga _ _).2 ((cycle_adj_indices hn z o).2 (Or.inl rfl))
  have hto : g t ≠ g o := by
    intro he
    have h := congrArg Fin.val (g.injective he)
    change n-1=1 at h
    omega
  have hot : ¬ G.Adj (g o) (g t) := by
    intro hadj
    have hc' := (cycle_adj_indices hn o t).1 ((hga _ _).1 hadj)
    have ho : o.val = 1 := rfl
    have ht : t.val = n-1 := rfl
    rcases hc' with e | e | e | e <;> omega
  have hgmem (j : Fin n) : g j ∈ H := by
    rw [← hg]
    exact ⟨j, rfl⟩
  -- Any attachment with no contact in [2,n-2] has all its rim contacts in {z,o,t}.
  have support_sub (x : V) (harc : ¬ HasContact G x (holeArc (by omega : 0<n) g 2 (n-2))) :
      supportIn G H x ⊆ {g z, g o, g t} := by
    rintro w ⟨hwadj, hwH⟩
    rw [← hg] at hwH
    obtain ⟨j, rfl⟩ := hwH
    have hjl := j.isLt
    have h' : j.val = 0 ∨ j.val = 1 ∨ j.val = n-1 := by
      by_contra hj
      exact harc ⟨g j, ⟨j.val, by omega, by omega, arcVertex_fin _ g j⟩, hwadj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h' with he | he | he
    · exact Or.inl (congrArg g (show j = z from Fin.ext he))
    · exact Or.inr (Or.inl (congrArg g (show j = o from Fin.ext he)))
    · exact Or.inr (Or.inr (congrArg g (show j = t from Fin.ext he)))
  have clone_of (x : V) (hx : x ∈ attachments G H) (hxh : G.Adj x h)
      (hs : 3 ≤ (supportIn G H x).ncard)
      (harc : ¬ HasContact G x (holeArc (by omega : 0<n) g 2 (n-2))) :
      CloneAt G H x h := by
    have hsub := support_sub x harc
    have hT : ({g z, g o, g t} : Set V).ncard ≤ 3 := by
      have h1 := Set.ncard_insert_le (g z) ({g o, g t} : Set V)
      have h2 := Set.ncard_insert_le (g o) ({g t} : Set V)
      have h3 := Set.ncard_singleton (g t)
      omega
    have heq : supportIn G H x = {g z, g o, g t} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hxo : G.Adj x (g o) := by
      have : g o ∈ supportIn G H x := by rw [heq]; simp
      exact this.1
    have hxt : G.Adj x (g t) := by
      have : g t ∈ supportIn G H x := by rw [heq]; simp
      exact this.1
    refine ⟨hx.1, by rw [← hz]; exact hgmem z, g o, hgmem o, g t, hgmem t,
      hto.symm, ?_, ?_, hot, ?_⟩
    · rw [← hz]; exact h01.symm
    · rw [← hz]; exact ht0.symm
    · intro w hw
      constructor
      · intro hwadj
        have hm : w ∈ supportIn G H x := ⟨hwadj, hw⟩
        rw [heq] at hm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with e | e | e
        · exact Or.inr (Or.inl (e.trans hz))
        · exact Or.inl e
        · exact Or.inr (Or.inr e)
      · rintro (e | e | e)
        · rw [e]; exact hxo
        · rw [e]; exact hxh
        · rw [e]; exact hxt
  by_cases hbA : HasContact G b (holeArc (by omega : 0<n) g 2 (n-2))
  · by_cases hcA : HasContact G c (holeArc (by omega : 0<n) g 2 (n-2))
    · exfalso
      apply attachment_arcs_impossible hG hM heff hb hc hne hno hn g hg hga
        (l := 0) (r := 0) (p := 2) (q := n-2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact ⟨g z, ⟨0, le_rfl, le_rfl, arcVertex_fin _ g z⟩, by rw [hz]; exact hbh⟩
      · exact ⟨g z, ⟨0, le_rfl, le_rfl, arcVertex_fin _ g z⟩, by rw [hz]; exact hch⟩
      · exact hbA
      · exact hcA
    · exact Or.inr (clone_of c hc hch hcS hcA)
  · exact Or.inl (clone_of b hb hbh hbS hbA)

omit [Fintype V] in
/-- A nonclone large attachment is not a clone at any base. -/
theorem clone_not_originalB {H : Set V} {b h : V}
    (hb : b ∈ originalB G H) : ¬ CloneAt G H b h :=
  fun hc => hb.2 ⟨h,hc⟩

/-- Two B-vertices with a shared contact are adjacent. The clone
disjunction of the shared-contact lemma, with B-vertices excluded from
being clones, gives the contradiction. -/
theorem nonclone_large_shared_contact_impossible {H : Set V} {a b h : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H)
    (haB : a ∈ originalB G H) (hbB : b ∈ originalB G H)
    (hne : a ≠ b) (hno : ¬ G.Adj a b)
    (hh : h ∈ H) (hah : G.Adj a h) (hbh : G.Adj b h) : False := by
  classical
  rcases large_shared_contact_clone hG hH hM heff
      (originalB_attachment haB) (originalB_attachment hbB) hne hno
      (originalB_card haB) (originalB_card hbB) hh hah hbh with hc | hc
  · exact clone_not_originalB haB hc
  · exact clone_not_originalB hbB hc

/-- Original claim (2). Equal odd trace parities force a shared
contact; the remaining local theta excludes a nonedge in B.

Manuscript proof: `lem:bases`.
-/
theorem nonclone_large_clique {H : Set V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hM : CutConnected G (antineighborhood G H)) (heff : EffectiveAttachments G H) :
    G.IsClique (originalB G H) := by
  classical
  intro a ha b hb hne
  by_contra hno
  have haA := originalB_attachment ha
  have hbA := originalB_attachment hb
  obtain ⟨P,hPM⟩ := exists_inducedPath_through hM (heff _ haA) (heff _ hbA)
  have hp : 1 ≤ P.length := by
    by_contra hn
    have he : P.length=0 := by omega
    exact hne (P.vertexAt_zero.symm.trans (he ▸ P.vertexAt_last))
  have ha3 := originalB_card ha
  have hb3 := originalB_card hb
  have hcard : 3 ≤ (supportIn G H a ∪ supportIn G H b).ncard :=
    ha3.trans (Set.ncard_le_ncard (by
      intro z hz
      exact Or.inl hz))
  have hpa := contact_card_odd hG hH haA.1 ha3
  have hpb := contact_card_odd hG hH hbA.1 hb3
  obtain ⟨h,hh,hah,hbh⟩ := rim_contacts_intersect_of_equal_parity
    hG hH P hp haA.1 hbA.1 hPM hcard (hpa.trans hpb.symm)
  exact nonclone_large_shared_contact_impossible hG hH hM heff ha hb hne hno hh hah hbh

end EvenHoleFreeGraphs
