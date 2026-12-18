module

public import EvenHoleFreeGraphs.Hole.CloneClique
public import EvenHoleFreeGraphs.Core.ParityDetour

/-! Direct adjacent-clone exclusion, without transferring hats to
a replacement hole.
The region containing the selected connector and the far rim
interval is connected. Between the selected clone and the
last rim vertex, the two short closures have lengths two and
three. The shared parity-detour lemma completes the proof.
-/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The local adjacent-clone obstruction, with the same hypotheses
as the older replacement-hole argument. -/
theorem clone_conflict_detour_impossible {H : Set V} {x c b a d s t : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (hx : HatAt G H x s t) (hc : CloneAt G H c a)
    (hb : CloneAt G H b d)
    (had : G.Adj a d) (hcb : c ≠ b) (hno : ¬ G.Adj c b)
    (hxc : x ≠ c) (_hxb : x ≠ b)
    (hsa : s ≠ a) (hta : t ≠ a) (hsd : s ≠ d) (htd : t ≠ d)
    (hnxc : ¬ G.Adj x c) (P : InducedPath G x b)
    (hP : P.interior ⊆ antineighborhood G (insert c H)) : False := by
  classical
  -- Orient the two adjacent bases at positions zero and one.
  obtain ⟨n,hn,g,hg,hga⟩ := hH
  have hnodd := hole_length_mod_two hG
    (show IsHoleOfLength G n H from ⟨hn,g,hg,hga⟩)
  have hH : IsHole G H := ⟨n,hn,g,hg,hga⟩
  have hn5 : 5 ≤ n := by omega
  have haH := hc.2.1
  have hdH := hb.2.1
  rw [← hg] at haH hdH
  obtain ⟨i,hi⟩ := haH
  obtain ⟨j,hj⟩ := hdH
  have hij : G.Adj (g i) (g j) := by rwa [hi,hj]
  obtain ⟨f,hfg,hfa,hzero,hone⟩ := orient_hole_edge_exact hn g hga i j hij
  have hf := hfg.trans hg
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  let l : Fin n := ⟨n-1,by omega⟩
  let w := f l
  have hz : f z = a := hzero.trans hi
  have ho : f o = d := hone.trans hj
  have hfH (i : Fin n) : f i ∈ H := by rw [← hf]; exact ⟨i,rfl⟩
  have rim0 (i : Fin n) : G.Adj a (f i) ↔ i.val=1 ∨ i.val+1=n := by
    rw [← hz,hfa,cycle_adj_indices hn]
    change (0+1=i.val ∨ i.val+1=0 ∨ (0=0 ∧ i.val+1=n) ∨
      (i.val=0 ∧ 0+1=n)) ↔ _
    omega
  have rim1 (i : Fin n) : G.Adj d (f i) ↔ i.val=0 ∨ i.val=2 := by
    rw [← ho,hfa,cycle_adj_indices hn]
    change (1+1=i.val ∨ i.val+1=1 ∨ (1=0 ∧ i.val+1=n) ∨
      (i.val=0 ∧ 1+1=n)) ↔ _
    omega
  -- The hat sees the far interval [3,n-1]. Its two contacts
  -- are distinct and neither has index zero or one.
  let T := holeInterval f 3 (n-1)
  have hT : CutConnected G T := holeInterval_connected hn f hfa (by omega) (by omega)
  have hTS : T ⊆ H := holeInterval_subset f hf _ _
  have hwT : w ∈ T := ⟨l,by change 3 ≤ n-1; omega,le_rfl,rfl⟩
  have hcontact : HasContact G x T := by
    have hsH := hx.2.1
    have htH := hx.2.2.1
    rw [← hf] at hsH htH
    obtain ⟨e,he⟩ := hsH
    obtain ⟨q,hq⟩ := htH
    have hs2 : 2 ≤ e.val := by
      by_contra h
      have hcase : e=z ∨ e=o := by
        rcases (show e.val=0 ∨ e.val=1 by omega) with h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      exact hcase.elim (fun h => hsa (he.symm.trans ((congrArg f h).trans hz)))
        (fun h => hsd (he.symm.trans ((congrArg f h).trans ho)))
    have ht2 : 2 ≤ q.val := by
      by_contra h
      have hcase : q=z ∨ q=o := by
        rcases (show q.val=0 ∨ q.val=1 by omega) with h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      exact hcase.elim (fun h => hta (hq.symm.trans ((congrArg f h).trans hz)))
        (fun h => htd (hq.symm.trans ((congrArg f h).trans ho)))
    by_cases he3 : 3 ≤ e.val
    · exact ⟨f e,⟨e,he3,by have := e.isLt; omega,rfl⟩,
        (hx.2.2.2.2 _ (hfH e)).2 (Or.inl he)⟩
    · have hq3 : 3 ≤ q.val := by
        by_contra h
        have heq : e=q := Fin.ext (by omega)
        exact hx.2.2.2.1.ne (he.symm.trans ((congrArg f heq).trans hq))
      exact ⟨f q,⟨q,hq3,by have := q.isLt; omega,rfl⟩,
        (hx.2.2.2.2 _ (hfH q)).2 (Or.inr hq)⟩
  -- The connected region is the whole selected connector and
  -- the far interval. We do not prescribe a second long path.
  let U := P.support ∪ T
  have hxP : x ∈ P.support := by
    have h := P.vertexAt_mem_support 0
    rwa [P.vertexAt_zero] at h
  have hbP : b ∈ P.support := by
    have h := P.vertexAt_mem_support P.length
    rwa [P.vertexAt_last] at h
  obtain ⟨v,hvT,hxv⟩ := hcontact
  have hU : CutConnected G U := P.support_connected.union_contact hT hxP hvT hxv
  have hxa : ¬ G.Adj a x := by
    intro h
    exact ((hx.2.2.2.2 a hc.2.1).1 h.symm).elim
      (fun e => hsa e.symm) (fun e => hta e.symm)
  have hxd : ¬ G.Adj d x := by
    intro h
    exact ((hx.2.2.2.2 d hb.2.1).1 h.symm).elim
      (fun e => hsd e.symm) (fun e => htd e.symm)
  have hPgeom (v : V) (hv : v ∈ P.support) :
      v ∉ H ∧ v ≠ c ∧
        (v ≠ b → ¬ G.Adj a v ∧ ¬ G.Adj d v ∧ ¬ G.Adj c v) := by
    rcases P.support_endpoint_or_interior hv with h|h|h
    · subst v
      exact ⟨hx.1,hxc,fun _ => ⟨hxa,hxd,fun h => hnxc h.symm⟩⟩
    · subst v
      exact ⟨hb.1,hcb.symm,fun h => False.elim (h rfl)⟩
    · have hm := hP h
      exact ⟨fun hv => hm.1 (Or.inr hv),fun hv => hm.1 (Or.inl hv),
        fun _ => ⟨fun he => hm.2 a (Or.inr hc.2.1) he.symm,
          fun he => hm.2 d (Or.inr hb.2.1) he.symm,
          fun he => hm.2 c (Or.inl rfl) he.symm⟩⟩
  have hTgeom (v : V) (hv : v ∈ T) :
      v ≠ a ∧ v ≠ d ∧ v ≠ c ∧ ¬ G.Adj d v ∧
        (v ≠ w → ¬ G.Adj a v ∧ ¬ G.Adj c v) := by
    obtain ⟨i,hi,hil,rfl⟩ := hv
    have hia : f i ≠ a := by
      intro h
      have he := congrArg Fin.val (f.injective (h.trans hz.symm))
      change i.val=0 at he
      omega
    have hid : f i ≠ d := by
      intro h
      have he := congrArg Fin.val (f.injective (h.trans ho.symm))
      change i.val=1 at he
      omega
    have hdi : ¬ G.Adj d (f i) := by
      intro h
      have := (rim1 i).1 h
      omega
    refine ⟨hia,hid,fun h => hc.1 (h ▸ hfH i),hdi,?_⟩
    intro hn
    have hai : ¬ G.Adj a (f i) := by
      intro h
      have he : i.val+1=n := by have := (rim0 i).1 h; omega
      exact hn (congrArg f (show i=l from Fin.ext (by change i.val=n-1; omega)))
    exact ⟨hai,fun h => ((hc.contact_iff hH (hfH i)).1 h).elim hia hai⟩
  -- Two-edge closure b-a-w, three-edge closure b-d-c-w.
  have hbw : b ≠ w := fun h => hb.1 (h.symm ▸ hfH l)
  have hba : G.Adj b a := hb.sees_base_and_neighbors hH hc.2.1 (Or.inr had.symm)
  have haw : G.Adj a w := (rim0 l).2 (Or.inr (by change n-1+1=n; omega))
  have hbd : G.Adj b d := hb.sees_base_and_neighbors hH hb.2.1 (Or.inl rfl)
  have hdc : G.Adj d c :=
    (hc.sees_base_and_neighbors hH hb.2.1 (Or.inr had)).symm
  have hcw : G.Adj c w := hc.sees_base_and_neighbors hH (hfH l) (Or.inr haw)
  apply connected_region_parity_detour_impossible hG hU
    (show b ∈ U from Or.inl hbP) (show w ∈ U from Or.inr hwT) hbw
    hba haw hbd hdc hcw (fun h => hno h.symm) (hTgeom w hwT).2.2.2.1
  · rintro (h|h)
    · exact (hPgeom a h).1 hc.2.1
    · exact (hTgeom a h).1 rfl
  · rintro (h|h)
    · exact (hPgeom d h).1 hb.2.1
    · exact (hTgeom d h).2.1 rfl
  · rintro (h|h)
    · exact (hPgeom c h).2.1 rfl
    · exact (hTgeom c h).2.2.1 rfl
  · intro v hv hvb hvw
    rcases hv with hv|hv
    · exact (hPgeom v hv).2.2 hvb
    · have hg := hTgeom v hv
      have hm := hg.2.2.2.2 hvw
      exact ⟨hm.1,hg.2.2.2.1,hm.2⟩

end EvenHoleFreeGraphs
