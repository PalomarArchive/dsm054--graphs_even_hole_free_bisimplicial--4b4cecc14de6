module

public import EvenHoleFreeGraphs.Core.ArcClosure
public import EvenHoleFreeGraphs.Core.LocalObstructions
public import Mathlib.Data.Finset.Max

/-! Elementary parity of attachment contacts on an induced hole.
The gap between consecutive contacts, unless its endpoints have
the wraparound edge, is odd. Triangles need no separate EHF lemma. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The hole interval from l to r, closed through a vertex v outside
the hole, is induced if there are no intermediate contacts and the
complementary interval has length at least two. -/
theorem contact_interval_hole {n : ℕ} (hn : 4 ≤ n)
    (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {v : V} (hv : v ∉ Set.range f) (l r : Fin n)
    (hlr : l.val + 2 ≤ r.val) (hwrap : r.val + 1 < n + l.val)
    (hl : G.Adj v (f l)) (hr : G.Adj v (f r))
    (hmid : ∀ i : Fin n, l.val < i.val → i.val < r.val → ¬ G.Adj v (f i)) :
    ∃ H, IsHoleOfLength G (r.val-l.val+2) H := by
  have hrb := r.isLt
  have hh := closed_arc_hole_exact hn f ha hv (l := l.val) (r := r.val)
    hlr hrb.le (by omega) (by
      intro i hi hir
      let t : Fin n := ⟨i,by omega⟩
      change G.Adj v (arcVertex (by omega : 0<n) f t.val) ↔ _
      rw [arcVertex_fin]
      constructor
      · intro h
        by_cases hleft : i=l.val
        · exact Or.inl hleft
        by_cases hright : i=r.val
        · exact Or.inr hright
        have hlt : l.val < t.val := by
          show l.val < i
          omega
        have hgt : t.val < r.val := by
          show i < r.val
          omega
        exact False.elim (hmid t hlt hgt h)
      · rintro (h | h)
        · rw [show t=l from Fin.ext h]
          exact hl
        · rw [show t=r from Fin.ext h]
          exact hr)
  exact ⟨_,hh⟩

omit [Fintype V] in
/-- The gap is odd. A one-edge gap makes a triangle; for longer
gaps use the induced hole above. The wraparound restriction is
essential when the two contacts are adjacent by the other arc.

Manuscript statement: `obs:rim-parity`.
-/
theorem contact_interval_odd {n : ℕ} (hn : 4 ≤ n)
    (hG : EvenHoleFree G) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {v : V} (hv : v ∉ Set.range f) (l r : Fin n)
    (hlr : l.val < r.val) (hwrap : r.val + 1 < n + l.val)
    (hl : G.Adj v (f l)) (hr : G.Adj v (f r))
    (hmid : ∀ i : Fin n, l.val < i.val → i.val < r.val → ¬ G.Adj v (f i)) :
    (r.val-l.val) % 2 = 1 := by
  by_cases h : l.val+2 ≤ r.val
  · obtain ⟨H,hH⟩ := contact_interval_hole hn f ha hv l r h hwrap hl hr hmid
    have hodd := hole_length_mod_two hG hH
    omega
  · omega

omit [Fintype V] in
/-- If an outside vertex `v` has exactly two contacts `x ≠ y` on a hole `H`, then
`x` and `y` are adjacent. Otherwise both arcs between them have odd length, so the
hole would have even length. Rotate to the first contact and use the reflected
orientation for the other arc.

Manuscript statement: `obs:rim-parity`.
-/
theorem two_contacts_adjacent {H : Set V} {v x y : V}
    (hG : EvenHoleFree G) (hH : IsHole G H) (hv : v ∉ H)
    (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y)
    (hc : ∀ t ∈ H, G.Adj v t ↔ t = x ∨ t = y) :
    G.Adj x y := by
  classical
  obtain ⟨n,hn,f,hf,ha⟩ := hH
  have hnodd := hole_length_mod_two hG (show IsHoleOfLength G n H from ⟨hn,f,hf,ha⟩)
  rw [← hf] at hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  let g := rotateEmbedding f i
  have hg := (rotateEmbedding_range f i).trans hf
  have hga : ∀ a b, G.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph n).Adj a b :=
    fun a b => (ha _ _).trans (rotateIndex_adj hn i a b)
  let z : Fin n := ⟨0,by omega⟩
  have hgz : g z = x := by
    change f (rotateIndex i z) = x
    rw [show z = (⟨0,by omega⟩ : Fin n) from rfl,rotateIndex_zero]
    exact hi
  obtain ⟨t,ht⟩ := rotateIndex_surjective i j
  have hgt : g t = y := by
    change f (rotateIndex i t) = y
    rw [ht]
    exact hj
  have htz : t.val ≠ 0 := by
    intro he
    have he' : t = z := Fin.ext he
    exact hne (hgz.symm.trans ((congrArg g he'.symm).trans hgt))
  by_contra hxy
  have ht2 : 2 ≤ t.val := by
    by_contra h
    have hadj := (hga z t).2 ((cycle_adj_indices hn z t).2
      (Or.inl (show z.val+1=t.val by change 0+1=t.val; omega)))
    rw [hgz, hgt] at hadj
    exact hxy hadj
  have htend : t.val+2 ≤ n := by
    by_contra h
    have hb := t.isLt
    have hadj := (hga z t).2 ((cycle_adj_indices hn z t).2
      (Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩))))
    exact hxy (hgz ▸ hgt ▸ hadj)
  have hmem (a : Fin n) : g a ∈ H := by
    rw [← hg]
    exact ⟨a,rfl⟩
  have hvc (a : Fin n) : G.Adj v (g a) ↔ a = z ∨ a = t := by
    rw [hc _ (hmem a)]
    exact ⟨fun h => h.elim (fun h => Or.inl (g.injective (h.trans hgz.symm)))
      (fun h => Or.inr (g.injective (h.trans hgt.symm))),
      fun h => h.elim (fun h => Or.inl ((congrArg g h).trans hgz)) (fun h => Or.inr ((congrArg g h).trans hgt))⟩
  have hfirst := contact_interval_odd hn hG g hga (show v ∉ Set.range g by rwa [hg])
    z t (by change 0<t.val; omega) (by change t.val+1<n+0; omega)
    ((hvc z).2 (Or.inl rfl)) ((hvc t).2 (Or.inr rfl))
    (fun a haz hat h => by
      rcases (hvc a).1 h with he | he
      · have he' := congrArg Fin.val he
        omega
      · have he' := congrArg Fin.val he
        omega)
  let q := rotateEmbedding g t
  have hq := (rotateEmbedding_range g t).trans hg
  have hqa : ∀ a b, G.Adj (q a) (q b) ↔ (SimpleGraph.cycleGraph n).Adj a b :=
    fun a b => (hga _ _).trans (rotateIndex_adj hn t a b)
  let u : Fin n := ⟨n-t.val,by omega⟩
  have hqz : q z = g t := by
    change g (rotateIndex t z) = g t
    rw [show z = (⟨0,by omega⟩ : Fin n) from rfl,rotateIndex_zero]
  have hqu : q u = g z := by
    change g (rotateIndex t u) = g z
    congr 1
    apply Fin.ext
    change (if t.val+u.val<n then t.val+u.val else t.val+u.val-n)=0
    dsimp [u]
    split <;> omega
  have hqvc (a : Fin n) : G.Adj v (q a) ↔ a = z ∨ a = u := by
    change G.Adj v (g (rotateIndex t a)) ↔ _
    rw [hvc]
    have hz' : rotateIndex t z = t := rotateIndex_zero t (by omega)
    have hu' : rotateIndex t u = z := g.injective hqu
    constructor
    · rintro (h | h)
      · exact Or.inr (rotateIndex_injective t (h.trans hu'.symm))
      · exact Or.inl (rotateIndex_injective t (h.trans hz'.symm))
    · rintro (rfl | rfl)
      · exact Or.inr hz'
      · exact Or.inl hu'
  have hsecond := contact_interval_odd hn hG q hqa (show v ∉ Set.range q by rwa [hq])
    z u (by change 0<n-t.val; omega) (by change n-t.val+1<n+0; omega)
    ((hqvc z).2 (Or.inl rfl)) ((hqvc u).2 (Or.inr rfl))
    (fun a haz hau h => by
      rcases (hqvc a).1 h with he | he
      · have he' := congrArg Fin.val he
        omega
      · have he' := congrArg Fin.val he
        omega)
  change (t.val-0)%2=1 at hfirst
  change (n-t.val-0)%2=1 at hsecond
  omega


/-- Consecutive elements of `S` differ by an odd amount. -/
def OddSuccessiveGaps (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b →
    (∀ t ∈ S, ¬ (a < t ∧ t < b)) → (b-a)%2 = 1

/-- Consecutive elements have opposite parity labels. The labels need
not be the indices themselves: a mixed contact trace can flip one colour. -/
def AlternatingParityLabels (S : Finset ℕ) (label : ℕ → ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b →
    (∀ t ∈ S, ¬ (a < t ∧ t < b)) → (label a + label b)%2 = 1

/-- An alternating sequence has odd cardinality precisely when its
extreme labels have equal parity. Induct on the largest index, without
introducing a sorted list or a signed sum. -/
theorem card_parity_of_alternating_labels (S : Finset ℕ) (label : ℕ → ℕ)
    (hgaps : AlternatingParityLabels S label)
    (a r : ℕ) (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x)
    (hr : r ∈ S) (hmax : ∀ x ∈ S, x ≤ r) :
    S.card % 2 = (label a + label r + 1)%2 := by
  revert a r
  revert hgaps
  induction S using Finset.induction_on_max with
  | empty =>
    intro hgaps a r ha
    simp at ha
  | insert c S hlt ih =>
    intro hgaps a r ha hmin hr hmax
    have hc : c ∉ S := fun h => (lt_irrefl c) (hlt c h)
    have hrmax : r = c := by
      have h₁ : c ≤ r := hmax c (Finset.mem_insert_self _ _)
      have h₂ : r ≤ c := by
        rcases Finset.mem_insert.mp hr with h | h
        · exact h.le
        · exact (hlt r h).le
      omega
    subst r
    by_cases hS : S.Nonempty
    · let b := S.max' hS
      have hb : b ∈ S := S.max'_mem _
      have hbmax : ∀ x ∈ S, x ≤ b := fun x hx => S.le_max' x hx
      have haS : a ∈ S := by
        rcases Finset.mem_insert.mp ha with he | he
        · have h₁ := hlt b hb
          have h₂ := hmin b (Finset.mem_insert_of_mem hb)
          omega
        · exact he
      have hgS : AlternatingParityLabels S label := by
        intro x hx y hy hxy hmid
        apply hgaps x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
        intro t ht h
        rcases Finset.mem_insert.mp ht with he | he
        · have := hlt y hy
          omega
        · exact hmid t he h
      have hprev := ih hgS a b haS
        (fun x hx => hmin x (Finset.mem_insert_of_mem hx)) hb hbmax
      have hlast := hgaps b (Finset.mem_insert_of_mem hb) c
        (Finset.mem_insert_self _ _) (hlt b hb) (by
          intro t ht h
          rcases Finset.mem_insert.mp ht with he | he
          · omega
          · have := hbmax t he
            omega)
      rw [Finset.card_insert_of_notMem hc]
      omega
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      have hac : a = c := by simpa using ha
      subst a
      simp
      omega

/-- With odd successive gaps, `|S| ≡ r - a + 1 (mod 2)`, where `a` and `r` are
arbitrary minimum and maximum elements of `S`. -/
theorem card_parity_of_odd_gaps_from (S : Finset ℕ)
    (hgaps : OddSuccessiveGaps S) (a r : ℕ)
    (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x)
    (hr : r ∈ S) (hmax : ∀ x ∈ S, x ≤ r) :
    S.card % 2 = (r-a+1)%2 := by
  have hlabels : AlternatingParityLabels S id := by
    intro x hx y hy hxy hmid
    have h := hgaps x hx y hy hxy hmid
    change (x+y)%2=1
    omega
  have h := card_parity_of_alternating_labels S id hlabels a r ha hmin hr hmax
  change S.card % 2 = (a+r+1)%2 at h
  have har := hmin r hr
  omega

/-- With odd successive gaps and `0 ∈ S`, `|S| ≡ r + 1 (mod 2)` where `r` is the
maximum of `S`. -/
theorem card_parity_of_odd_gaps (S : Finset ℕ)
    (hzero : 0 ∈ S) (hgaps : OddSuccessiveGaps S)
    (r : ℕ) (hr : r ∈ S) (hmax : ∀ x ∈ S, x ≤ r) :
    S.card % 2 = (r+1)%2 := by
  simpa using card_parity_of_odd_gaps_from S hgaps 0 r hzero
    (fun x _ => Nat.zero_le x) hr hmax

omit [Fintype V] in
/-- Three or more contacts on an induced hole have odd cardinality.
Use the consecutive-contact gaps in a rotated enumeration starting
at a contact, and the final gap back to that contact.

Manuscript statement: `obs:rim-parity`.
-/
theorem contact_card_odd {H : Set V} {v : V}
    (hG : EvenHoleFree G) (hH : IsHole G H) (hv : v ∉ H)
    (hc : 3 ≤ (supportIn G H v).ncard) :
    (supportIn G H v).ncard % 2 = 1 := by
  classical
  obtain ⟨n,hn,f,hf,ha⟩ := hH
  have hnodd := hole_length_mod_two hG (show IsHoleOfLength G n H from ⟨hn,f,hf,ha⟩)
  have hne : (supportIn G H v).Nonempty := by
    by_contra h
    have h' : supportIn G H v = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [h',Set.ncard_empty] at hc
    omega
  obtain ⟨x,hx⟩ := hne
  have hxH : x ∈ H := hx.2
  rw [← hf] at hxH
  obtain ⟨i,hi⟩ := hxH
  let g := rotateEmbedding f i
  have hg := (rotateEmbedding_range f i).trans hf
  have hga : ∀ a b, G.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph n).Adj a b :=
    fun a b => (ha _ _).trans (rotateIndex_adj hn i a b)
  let z : Fin n := ⟨0,by omega⟩
  have hgz : g z = x := by
    change f (rotateIndex i z) = x
    rw [show z = (⟨0,by omega⟩ : Fin n) from rfl,rotateIndex_zero]
    exact hi
  have hz : G.Adj v (g z) := by rw [hgz]; exact hx.1
  let T : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj v (g i))
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let S := T.map e
  have hT (a : Fin n) : a ∈ T ↔ G.Adj v (g a) := by simp [T]
  have hS (a : ℕ) : a ∈ S ↔ ∃ ha : a < n, G.Adj v (g ⟨a,ha⟩) := by
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := Finset.mem_map.mp h
      change b.val = a at he
      subst a
      exact ⟨b.isLt,(hT b).1 hb⟩
    · rintro ⟨ha,hadj⟩
      exact Finset.mem_map.mpr ⟨⟨a,ha⟩,(hT _).2 hadj,rfl⟩
  have himage : g '' (T : Set (Fin n)) = supportIn G H v := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨(hT a).1 ha,?_⟩
      rw [← hg]
      exact ⟨a,rfl⟩
    · intro hy
      have hyH := hy.2
      rw [← hg] at hyH
      obtain ⟨a,rfl⟩ := hyH
      exact ⟨a,(hT a).2 hy.1,rfl⟩
  have hcard : S.card = (supportIn G H v).ncard := by
    rw [← himage,Set.ncard_image_of_injective _ g.injective,Set.ncard_coe_finset]
    exact Finset.card_map _
  have hSc : 3 ≤ S.card := by rw [hcard]; exact hc
  have hzS : 0 ∈ S := (hS 0).2 ⟨by omega,hz⟩
  let r := S.max' ⟨0,hzS⟩
  have hr : r ∈ S := S.max'_mem _
  have hrmax (a : ℕ) (ha : a ∈ S) : a ≤ r := S.le_max' a ha
  obtain ⟨hrn,hradj⟩ := (hS r).1 hr
  have hr2 : 2 ≤ r := by
    by_contra h
    have hsub : S ⊆ ({0,1} : Finset ℕ) := by
      intro a ha
      have := hrmax a ha
      have he : a=0 ∨ a=1 := by omega
      simpa using he
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  have hgv : v ∉ Set.range g := by rwa [hg]
  have hgaps : OddSuccessiveGaps S := by
    intro a ha b hb hab hmid
    obtain ⟨han,haa⟩ := (hS a).1 ha
    obtain ⟨hbn,hbb⟩ := (hS b).1 hb
    have hwrap : b+1 < n+a := by
      by_contra h
      have h0 : a = 0 := by omega
      have hn' : b+1=n := by omega
      have hsub : S ⊆ ({a,b} : Finset ℕ) := by
        intro t ht
        obtain ⟨htn,_⟩ := (hS t).1 ht
        have hno := hmid t ht
        have he : t=a ∨ t=b := by omega
        simpa using he
      have hle := Finset.card_le_card hsub
      have hne : a ≠ b := by omega
      simp [hne] at hle
      omega
    exact contact_interval_odd hn hG g hga hgv ⟨a,han⟩ ⟨b,hbn⟩ hab hwrap haa hbb
      (fun t hta htb ht => hmid t.val ((hS t.val).2 ⟨t.isLt,ht⟩) ⟨hta,htb⟩)
  have hlinear := card_parity_of_odd_gaps S hzS hgaps r hr hrmax
  -- Rotate to the last contact. The interval back to zero contains
  -- no further contacts; its length is n-r.
  let t : Fin n := ⟨r,hrn⟩
  let q := rotateEmbedding g t
  have hq := (rotateEmbedding_range g t).trans hg
  have hqa : ∀ a b, G.Adj (q a) (q b) ↔ (SimpleGraph.cycleGraph n).Adj a b :=
    fun a b => (hga _ _).trans (rotateIndex_adj hn t a b)
  let u : Fin n := ⟨n-r,by omega⟩
  have hqz : q z = g t := by
    change g (rotateIndex t z) = g t
    rw [show z = (⟨0,by omega⟩ : Fin n) from rfl,rotateIndex_zero]
  have hqu : q u = g z := by
    change g (rotateIndex t u) = g z
    congr 1
    apply Fin.ext
    change (if r+(n-r)<n then r+(n-r) else r+(n-r)-n)=0
    split <;> omega
  have hlast := contact_interval_odd hn hG q hqa (show v ∉ Set.range q by rwa [hq])
    z u (by change 0<n-r; omega) (by change n-r+1<n+0; omega)
    (by rw [hqz]; exact hradj) (by rw [hqu]; exact hz)
    (by
      intro a ha hau hadj
      change 0 < a.val at ha
      change a.val < n-r at hau
      have hidx : (rotateIndex t a).val = r+a.val := by
        change (if r+a.val<n then r+a.val else r+a.val-n)=_
        rw [ite_eq_left (by omega)]
      have hmem : (rotateIndex t a).val ∈ S :=
        (hS _).2 ⟨(rotateIndex t a).isLt,hadj⟩
      have := hrmax _ hmem
      omega)
  change (n-r-0)%2=1 at hlast
  rw [← hcard]
  omega

end EvenHoleFreeGraphs
