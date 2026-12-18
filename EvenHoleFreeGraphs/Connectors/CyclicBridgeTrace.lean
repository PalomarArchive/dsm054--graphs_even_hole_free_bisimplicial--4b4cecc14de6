module

public import EvenHoleFreeGraphs.Connectors.ConnectorParity
public import EvenHoleFreeGraphs.Connectors.ContactParity
public import EvenHoleFreeGraphs.Core.PathParity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Cyclic contact-gap parity, with shared contacts retaining both
colours. Separate the local induced-cycle certificates from the
finite arithmetic of one traversal of the rim. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The endpoints of a rim gap share at least one bridge colour. -/
def SharedBridgeColour (G : SimpleGraph V) (s t u v : V) : Prop :=
  (G.Adj s u ∧ G.Adj s v) ∨ (G.Adj t u ∧ G.Adj t v)

omit [Fintype V] in
/-- An arc whose only contacts with an exterior vertex are its
endpoints has odd length, including a one-edge arc. -/
theorem closed_arc_gap_odd {n : ℕ} (hn : 4 ≤ n)
    (hG : EvenHoleFree G) (f : Fin n ↪ V)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {s : V} (hs : s ∉ Set.range f)
    {l r : ℕ} (hlr : l < r) (hr : r ≤ n) (hspan : r+2 ≤ n+l)
    (hc : ∀ i, l ≤ i → i ≤ r →
      (G.Adj s (arcVertex (by omega : 0 < n) f i) ↔ i=l ∨ i=r)) :
    (r-l)%2=1 := by
  by_cases h : l+2 ≤ r
  · have hodd := hole_length_mod_two hG
      (closed_arc_hole_exact hn f ha hs h hr hspan hc)
    omega
  · omega

omit [Fintype V] in
/-- Local gap law: shared-colour gaps are odd; mixed gaps have
parity opposite to the bridge length. The right index may be n,
representing the repeated initial rim vertex. -/
theorem cyclic_bridge_gap_parity {H : Set V} {s t : V}
    (hG : EvenHoleFree G) (B : InducedPath G s t) (hp : 1 ≤ B.length)
    (hs : s∉H) (ht : t∉H) (hM : B.interior ⊆ antineighborhood G H)
    {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f=H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    {l r : ℕ} (hlr : l < r) (hr : r ≤ n) (hspan : r+2 ≤ n+l)
    (hl : G.Adj s (arcVertex (by omega : 0 < n) f l) ∨
      G.Adj t (arcVertex (by omega : 0 < n) f l))
    (hR : G.Adj s (arcVertex (by omega : 0 < n) f r) ∨
      G.Adj t (arcVertex (by omega : 0 < n) f r))
    (hmid : ∀ i, l < i → i < r →
      ¬ G.Adj s (arcVertex (by omega : 0 < n) f i) ∧
      ¬ G.Adj t (arcVertex (by omega : 0 < n) f i)) :
    ((SharedBridgeColour G s t (arcVertex (by omega : 0 < n) f l)
      (arcVertex (by omega : 0 < n) f r) → (r-l)%2=1) ∧
    (¬ SharedBridgeColour G s t (arcVertex (by omega : 0 < n) f l)
      (arcVertex (by omega : 0 < n) f r) → (r-l+B.length)%2=1)) := by
  have hsout : s∉Set.range f := by rwa [hf]
  have htout : t∉Set.range f := by rwa [hf]
  have both (v : V)
      (hv : v∉Set.range f)
      (hvl : G.Adj v (arcVertex (by omega : 0 < n) f l))
      (hvr : G.Adj v (arcVertex (by omega : 0 < n) f r))
      (hvm : ∀ i, l < i → i < r → ¬ G.Adj v (arcVertex (by omega : 0 < n) f i)) :
      (r-l)%2=1 := by
    apply closed_arc_gap_odd hn hG f ha hv hlr hr hspan
    intro i hi hir
    constructor
    · intro h
      by_contra hne
      exact hvm i (by omega) (by omega) h
    · rintro (he|he)
      · rw [he]
        exact hvl
      · rw [he]
        exact hvr
  have only (v : V) (k q : ℕ)
      (hkq : (k=l ∧ q=r) ∨ (k=r ∧ q=l))
      (hvk : G.Adj v (arcVertex (by omega : 0 < n) f k))
      (hvq : ¬ G.Adj v (arcVertex (by omega : 0 < n) f q))
      (hvm : ∀ i, l < i → i < r → ¬ G.Adj v (arcVertex (by omega : 0 < n) f i)) :
      ∀ i, l ≤ i → i ≤ r → (G.Adj v (arcVertex (by omega : 0 < n) f i) ↔ i = k) := by
    intro i hi hir
    constructor
    · intro h
      by_contra hne
      by_cases he : i=q
      · exact hvq (he ▸ h)
      · rcases hkq with ⟨hk,hq⟩|⟨hk,hq⟩ <;>
          exact hvm i (by omega) (by omega) h
    · intro he
      rw [he]
      exact hvk
  constructor
  · intro h
    rcases h with ⟨hsl,hsr⟩|⟨htl,htr⟩
    · exact both s hsout hsl hsr (fun i hi hir => (hmid i hi hir).1)
    · exact both t htout htl htr (fun i hi hir => (hmid i hi hir).2)
  · intro h
    rcases hl with hsl|htl
    · have hsr : ¬ G.Adj s (arcVertex (by omega : 0 < n) f r) :=
        fun hsr => h (Or.inl ⟨hsl,hsr⟩)
      have htr := hR.resolve_left hsr
      have htl : ¬ G.Adj t (arcVertex (by omega : 0 < n) f l) :=
        fun htl => h (Or.inr ⟨htl,htr⟩)
      have hodd := connector_arc_odd hG B hp hs ht hM hn f hf ha hlr.le hr hspan false
        (only s l r (Or.inl ⟨rfl,rfl⟩) hsl hsr (fun i hi hir => (hmid i hi hir).1))
        (only t r l (Or.inr ⟨rfl,rfl⟩) htr htl (fun i hi hir => (hmid i hi hir).2))
      omega
    · have htr : ¬ G.Adj t (arcVertex (by omega : 0 < n) f r) :=
        fun htr => h (Or.inr ⟨htl,htr⟩)
      have hsr := hR.resolve_right htr
      have hsl : ¬ G.Adj s (arcVertex (by omega : 0 < n) f l) :=
        fun hsl => h (Or.inl ⟨hsl,hsr⟩)
      have hodd := connector_arc_odd hG B hp hs ht hM hn f hf ha hlr.le hr hspan true
        (only s r l (Or.inr ⟨rfl,rfl⟩) hsr hsl (fun i hi hir => (hmid i hi hir).1))
        (only t l r (Or.inl ⟨rfl,rfl⟩) htl htr (fun i hi hir => (hmid i hi hir).2))
      omega

/-- Summing the parity equations of `k` consecutive gaps: the total of the gap
lengths and mixed weights has parity `k` (mod 2). -/
theorem cyclic_gap_parity_sum (pos mixed : ℕ → ℕ) (k : ℕ)
    (hmono : ∀ i < k, pos i ≤ pos (i+1))
    (hgaps : ∀ i < k, (pos (i+1)-pos i+mixed i)%2=1) :
    (pos k-pos 0+(∑ i ∈ Finset.range k, mixed i))%2=k%2 := by
  revert hmono hgaps
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro hmono hgaps
    have hprev := ih (fun i hi => hmono i (by omega))
      (fun i hi => hgaps i (by omega))
    have hstep := hgaps k (by omega)
    have hle := hmono k (by omega)
    have hprefix : ∀ j ≤ k, pos 0 ≤ pos j := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ j hj =>
        intro hjk
        exact (hj (by omega)).trans (hmono j (by omega))
    have hfirst := hprefix k le_rfl
    rw [Finset.sum_range_succ]
    omega


/-- Enumerate a finite set of natural indices in increasing order.
The function is total; only indices below the cardinality are used. -/
theorem exists_ordered_finset_indices (S : Finset ℕ) :
    ∃ pos : ℕ → ℕ,
      (∀ i, i < S.card → pos i ∈ S) ∧
      (∀ x ∈ S, ∃ i, i < S.card ∧ pos i=x) ∧
      (∀ i j, i < j → j < S.card → pos i < pos j) := by
  let e := S.orderEmbOfFin rfl
  refine ⟨fun i => if h : i < S.card then e ⟨i,h⟩ else 0, ?_, ?_, ?_⟩
  · intro i hi
    show (if h : i < S.card then e ⟨i,h⟩ else 0) ∈ S
    rw [dite_eq_left hi]
    exact Finset.orderEmbOfFin_mem S rfl ⟨i,hi⟩
  · intro x hx
    have hr : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨j,hj⟩ := hr
    exact ⟨j.1,j.2,by simpa [j.2] using hj⟩
  · intro i j hij hj
    have hi : i < S.card := by omega
    simp only [dite_eq_left hi, dite_eq_left hj]
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)

/-- The last index of the cyclic enumeration repeats the initial
contact at position n. Strict increase and completeness are retained. -/
theorem exists_cyclic_finset_indices (S : Finset ℕ) {n : ℕ}
    (hzero : 0 ∈ S) (hbound : ∀ x ∈ S, x < n) :
    ∃ pos : ℕ → ℕ, pos 0=0 ∧ pos S.card=n ∧
      (∀ i, i < S.card → pos i ∈ S) ∧
      (∀ x ∈ S, ∃ i, i < S.card ∧ pos i=x) ∧
      (∀ i j, i < j → j ≤ S.card → pos i < pos j) := by
  obtain ⟨p,hm,hcover,horder⟩ := exists_ordered_finset_indices S
  obtain ⟨j,hj,hj0⟩ := hcover 0 hzero
  have hp0 : p 0=0 := by
    by_cases h : j=0
    · simpa [h] using hj0
    · have hlt := horder 0 j (by omega) hj
      omega
  let pos (i : ℕ) := if i < S.card then p i else n
  refine ⟨pos,?_,?_,?_,?_,?_⟩
  · simpa [pos,show 0 < S.card by omega] using hp0
  · simp [pos]
  · intro i hi
    simpa [pos,hi] using hm i hi
  · intro x hx
    obtain ⟨i,hi,he⟩ := hcover x hx
    exact ⟨i,hi,by simpa [pos,hi] using he⟩
  · intro i j hij hj
    have hi : i < S.card := by omega
    by_cases h : j < S.card
    · simpa [pos,hi,h] using horder i j hij h
    · simpa [pos,hi,h] using hbound (p i) (hm i hi)

/-- Along a strictly increasing enumeration, positions grow by at least one per step. -/
theorem ordered_index_distance (pos : ℕ → ℕ) (k : ℕ)
    (horder : ∀ i j, i < j → j ≤ k → pos i < pos j) :
    ∀ i j, i ≤ j → j ≤ k → pos i+(j-i) ≤ pos j := by
  intro i j
  induction j with
  | zero =>
    intro hij hj
    have he : i=0 := by omega
    simp [he]
  | succ j ih =>
    intro hij hj
    by_cases he : i=j+1
    · simp [he]
    · have hprev := ih (by omega) (by omega)
      have hstep := horder j (j+1) (by omega) hj
      omega

/-- Union of the two exterior contact traces, in natural rim indices. -/
noncomputable def rimBridgeTrace {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V)
    (G : SimpleGraph V) (s t : V) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i =>
    G.Adj s (arcVertex hn f i) ∨ G.Adj t (arcVertex hn f i))

omit [Fintype V] in
/-- Membership in `rimBridgeTrace` is an index below `n` with a contact from `s` or `t`. -/
theorem mem_rimBridgeTrace {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V)
    (s t : V) (i : ℕ) :
    i ∈ rimBridgeTrace hn f G s t ↔ i < n ∧
      (G.Adj s (arcVertex hn f i) ∨ G.Adj t (arcVertex hn f i)) := by
  classical
  simp [rimBridgeTrace]

/-- Parity weight of the gap from `pos i` to `pos (i+1)`: zero when its endpoints
share a bridge colour, and `d % 2` otherwise. -/
noncomputable def rimMixedWeight (G : SimpleGraph V) (s t : V)
    {n : ℕ} (hn : 0 < n) (f : Fin n ↪ V) (pos : ℕ → ℕ) (d i : ℕ) : ℕ := by
  classical
  exact if SharedBridgeColour G s t (arcVertex hn f (pos i))
    (arcVertex hn f (pos (i+1))) then 0 else d%2

omit [Fintype V] in
/-- Global cyclic bridge parity, with the rim rotated to begin at a
contact. The returned enumeration is complete and increasing, so the
weighted sum counts exactly the mixed gaps of one rim traversal. -/
theorem cyclic_bridge_trace_count {H : Set V} {s t : V}
    (hG : EvenHoleFree G) (B : InducedPath G s t) (hp : 1 ≤ B.length)
    (hs : s∉H) (ht : t∉H) (hM : B.interior ⊆ antineighborhood G H)
    {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f=H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    (hzero : 0 ∈ rimBridgeTrace (by omega : 0 < n) f G s t)
    (hcard : 3 ≤ (rimBridgeTrace (by omega : 0 < n) f G s t).card) :
    let S := rimBridgeTrace (by omega : 0 < n) f G s t
    ∃ pos : ℕ → ℕ, pos 0=0 ∧ pos S.card=n ∧
      (∀ i, i < S.card → pos i ∈ S) ∧
      (∀ x ∈ S, ∃ i, i < S.card ∧ pos i=x) ∧
      (∀ i j, i < j → j ≤ S.card → pos i < pos j) ∧
      (1+(∑ i ∈ Finset.range S.card,
        rimMixedWeight G s t (by omega : 0 < n) f pos B.length i))%2=S.card%2 := by
  classical
  let S := rimBridgeTrace (by omega : 0 < n) f G s t
  change 3 ≤ S.card at hcard
  have hS (i : ℕ) : i ∈ S ↔ i < n ∧
      (G.Adj s (arcVertex (by omega : 0 < n) f i) ∨
        G.Adj t (arcVertex (by omega : 0 < n) f i)) :=
    mem_rimBridgeTrace (by omega) f s t i
  obtain ⟨pos,hp0,hpend,hmem,hcover,horder⟩ :=
    exists_cyclic_finset_indices S hzero (fun x hx => ((hS x).1 hx).1)
  have hdist := ordered_index_distance pos S.card horder
  have hmono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ S.card) : pos a ≤ pos b := by
    have := hdist a b hab hb
    omega
  have hcontacts (i : ℕ) (hi : i ≤ S.card) :
      G.Adj s (arcVertex (by omega : 0 < n) f (pos i)) ∨
        G.Adj t (arcVertex (by omega : 0 < n) f (pos i)) := by
    by_cases h : i < S.card
    · exact ((hS _).1 (hmem i h)).2
    · have he : i=S.card := by omega
      rw [he,hpend,arcVertex_end]
      exact ((hS 0).1 hzero).2
  have hgaps (i : ℕ) (hi : i < S.card) :
      (pos (i+1)-pos i+
        rimMixedWeight G s t (by omega : 0 < n) f pos B.length i)%2=1 := by
    have hlt := horder i (i+1) (by omega) (by omega)
    have hprefix := hdist 0 i (Nat.zero_le _) (by omega)
    have hsuffix := hdist (i+1) S.card (by omega) le_rfl
    have hr : pos (i+1) ≤ n := by omega
    have hspan : pos (i+1)+2 ≤ n+pos i := by omega
    have hmid (j : ℕ) (hj : pos i < j) (hjr : j < pos (i+1)) :
        ¬ G.Adj s (arcVertex (by omega : 0 < n) f j) ∧
        ¬ G.Adj t (arcVertex (by omega : 0 < n) f j) := by
      have hnmem : j ∉ S := by
        intro h
        obtain ⟨k,hk,hkj⟩ := hcover j h
        by_cases hki : k ≤ i
        · have := hmono k i hki (by omega)
          omega
        · have := hmono (i+1) k (by omega) (by omega)
          omega
      exact ⟨fun h => hnmem ((hS j).2 ⟨by omega,Or.inl h⟩),
        fun h => hnmem ((hS j).2 ⟨by omega,Or.inr h⟩)⟩
    have h := cyclic_bridge_gap_parity hG B hp hs ht hM hn f hf ha
      hlt hr hspan (hcontacts i (by omega)) (hcontacts (i+1) (by omega)) hmid
    by_cases hc : SharedBridgeColour G s t
      (arcVertex (by omega : 0 < n) f (pos i))
      (arcVertex (by omega : 0 < n) f (pos (i+1)))
    · simpa [rimMixedWeight,hc] using h.1 hc
    · have hm := h.2 hc
      simp only [rimMixedWeight,ite_eq_right hc]
      omega
  have hsum := cyclic_gap_parity_sum pos
    (rimMixedWeight G s t (by omega : 0 < n) f pos B.length) S.card
    (fun i hi => (horder i (i+1) (by omega) (by omega)).le) hgaps
  have hnodd := hole_length_mod_two hG
    (show IsHoleOfLength G n H from ⟨hn,f,hf,ha⟩)
  refine ⟨pos,hp0,hpend,hmem,hcover,horder,?_⟩
  rw [hp0,hpend,Nat.sub_zero] at hsum
  try dsimp only [S] at hsum ⊢
  omega


/-- A parity contribution equal to the difference of two successive
binary labels telescopes. Addition and subtraction agree modulo two.
In particular, a closed traversal has an even total contribution. -/
theorem transition_parity_sum (label weight : ℕ → ℕ) (k : ℕ)
    (hstep : ∀ i, i < k → (weight i)%2=(label i+label (i+1))%2) :
    (∑ i ∈ Finset.range k, weight i)%2=(label 0+label k)%2 := by
  revert hstep
  induction k with
  | zero =>
    intro _
    simp ; omega
  | succ k ih =>
    intro hstep
    have hprev := ih (fun i hi => hstep i (by omega))
    have hlast := hstep k (by omega)
    rw [Finset.sum_range_succ]
    omega

omit [Fintype V] in
/-- For disjoint rim traces, mixed gaps are precisely the changes
of a binary colour label. Their weighted contribution around the
rim is even, so the union has odd cardinality. -/
theorem disjoint_rim_bridge_trace_odd {H : Set V} {s t : V}
    (hG : EvenHoleFree G) (B : InducedPath G s t) (hp : 1 ≤ B.length)
    (hs : s∉H) (ht : t∉H) (hM : B.interior ⊆ antineighborhood G H)
    {n : ℕ} (hn : 4 ≤ n) (f : Fin n ↪ V) (hf : Set.range f=H)
    (ha : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
    (hzero : 0 ∈ rimBridgeTrace (by omega : 0 < n) f G s t)
    (hcard : 3 ≤ (rimBridgeTrace (by omega : 0 < n) f G s t).card)
    (hdis : ∀ z ∈ H, G.Adj s z → ¬ G.Adj t z) :
    (rimBridgeTrace (by omega : 0 < n) f G s t).card%2=1 := by
  classical
  let S := rimBridgeTrace (by omega : 0 < n) f G s t
  change 3 ≤ S.card at hcard
  change S.card%2=1
  obtain ⟨pos,hp0,hpend,hmem,hcover,horder,hpar⟩ :=
    cyclic_bridge_trace_count hG B hp hs ht hM hn f hf ha hzero hcard
  change (1+(∑ i ∈ Finset.range S.card,
    rimMixedWeight G s t (by omega : 0 < n) f pos B.length i))%2=S.card%2 at hpar
  let v (i : ℕ) := arcVertex (by omega : 0 < n) f (pos i)
  have hV (i : ℕ) : v i ∈ H := by
    rw [← hf]
    exact ⟨arcIndex (by omega : 0 < n) (pos i),rfl⟩
  have hcontact (i : ℕ) (hi : i ≤ S.card) : G.Adj s (v i) ∨ G.Adj t (v i) := by
    by_cases h : i < S.card
    · exact ((mem_rimBridgeTrace (G:=G) (by omega) f s t (pos i)).1 (hmem i h)).2
    · have he : i=S.card := by omega
      change G.Adj s (arcVertex _ f (pos i)) ∨ G.Adj t (arcVertex _ f (pos i))
      rw [he,hpend,arcVertex_end]
      exact ((mem_rimBridgeTrace (G:=G) (by omega) f s t 0).1 hzero).2
  have hsame : v S.card=v 0 := by
    change arcVertex _ f (pos S.card)=arcVertex _ f (pos 0)
    rw [hpend,hp0,arcVertex_end]
  let label (i : ℕ) := if G.Adj t (v i) then B.length%2 else 0
  have hlabel : label S.card=label 0 := by
    simp only [label,hsame]
  have hstep (i : ℕ) (hi : i < S.card) :
      (rimMixedWeight G s t (by omega : 0 < n) f pos B.length i)%2=
        (label i+label (i+1))%2 := by
    have hl := hcontact i (by omega)
    have hr := hcontact (i+1) (by omega)
    have hdl := hdis _ (hV i)
    have hdr := hdis _ (hV (i+1))
    unfold rimMixedWeight
    change (if SharedBridgeColour G s t (v i) (v (i+1)) then 0 else B.length%2)%2=
      (label i+label (i+1))%2
    by_cases htl : G.Adj t (v i) <;> by_cases htr : G.Adj t (v (i+1))
    · simp [SharedBridgeColour,htl,htr,label] ; omega
    · have hsr := hr.resolve_right htr
      have hsl : ¬ G.Adj s (v i) := fun h => hdl h htl
      simp [SharedBridgeColour,htl,htr,hsl,hsr,label]
    · have hsl := hl.resolve_right htl
      have hsr : ¬ G.Adj s (v (i+1)) := fun h => hdr h htr
      simp [SharedBridgeColour,htl,htr,hsl,hsr,label]
    · have hsl := hl.resolve_right htl
      have hsr := hr.resolve_right htr
      simp [SharedBridgeColour,htl,htr,hsl,hsr,label]
  have hsum := transition_parity_sum label
    (rimMixedWeight G s t (by omega : 0 < n) f pos B.length) S.card hstep
  rw [hlabel] at hsum
  omega


omit [Fintype V] in
/-- The natural-index trace has exactly the cardinality of the
union of the two ordinary rim-neighbour sets. -/
theorem rimBridgeTrace_card {H : Set V} {n : ℕ} (hn : 0 < n)
    (f : Fin n ↪ V) (hf : Set.range f=H) (s t : V) :
    (rimBridgeTrace hn f G s t).card=
      (supportIn G H s ∪ supportIn G H t).ncard := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj s (f i) ∨ G.Adj t (f i))
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hT (i : Fin n) : i ∈ T ↔ G.Adj s (f i) ∨ G.Adj t (f i) := by simp [T]
  have heq : T.map e = rimBridgeTrace hn f G s t := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
      change j.val=i at he
      subst i
      apply (mem_rimBridgeTrace hn f s t j.val).2
      rw [arcVertex_fin]
      exact ⟨j.isLt,(hT j).1 hj⟩
    · intro hi
      obtain ⟨hin,hc⟩ := (mem_rimBridgeTrace hn f s t i).1 hi
      let j : Fin n := ⟨i,hin⟩
      have hj : arcVertex hn f i=f j := arcVertex_fin hn f j
      rw [hj] at hc
      exact Finset.mem_map.mpr ⟨j,(hT j).2 hc,rfl⟩
  have himage : f '' (T : Set (Fin n)) = supportIn G H s ∪ supportIn G H t := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      have hH : f i ∈ H := by rw [← hf]; exact ⟨i,rfl⟩
      rcases (hT i).1 hi with h|h
      · exact Or.inl ⟨h,hH⟩
      · exact Or.inr ⟨h,hH⟩
    · intro hz
      have hH : z ∈ H := hz.elim (fun h => h.2) (fun h => h.2)
      rw [← hf] at hH
      obtain ⟨i,rfl⟩ := hH
      exact ⟨i,(hT i).2 (hz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)),rfl⟩
  rw [← heq,← himage,Set.ncard_image_of_injective _ f.injective,Set.ncard_coe_finset]
  exact Finset.card_map _

omit [Fintype V] in
/-- Disjoint contact sets on a hole: if `s` and `t` have disjoint contacts on the
hole `H` and their union has at least three vertices, the union has odd size.

Manuscript statement: `lem:rim-traces`.
-/
theorem disjoint_rim_contacts_odd {H : Set V} {s t : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (B : InducedPath G s t) (hp : 1 ≤ B.length)
    (hs : s∉H) (ht : t∉H) (hM : B.interior ⊆ antineighborhood G H)
    (hcard : 3 ≤ (supportIn G H s ∪ supportIn G H t).ncard)
    (hdis : Disjoint (supportIn G H s) (supportIn G H t)) :
    (supportIn G H s ∪ supportIn G H t).ncard%2=1 := by
  classical
  have hne : (supportIn G H s ∪ supportIn G H t).Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    rw [he,Set.ncard_empty] at hcard
    omega
  obtain ⟨z,hz⟩ := hne
  have hzH : z∈H := hz.elim (fun h => h.2) (fun h => h.2)
  obtain ⟨n,hn,f,hf,ha⟩ := hH
  rw [← hf] at hzH
  obtain ⟨j,hj⟩ := hzH
  let g := rotateEmbedding f j
  have hg := (rotateEmbedding_range f j).trans hf
  have hga : ∀ a b, G.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph n).Adj a b :=
    fun a b => (ha _ _).trans (rotateIndex_adj hn j a b)
  let zero : Fin n := ⟨0,by omega⟩
  have hzero : arcVertex (by omega : 0 < n) g 0=z := by
    rw [show arcVertex (by omega : 0 < n) g 0=g zero from arcVertex_fin _ g zero]
    change f (rotateIndex j zero)=z
    rw [show zero=(⟨0,by omega⟩ : Fin n) from rfl,rotateIndex_zero]
    exact hj
  have hz0 : 0 ∈ rimBridgeTrace (by omega : 0 < n) g G s t := by
    apply (mem_rimBridgeTrace (by omega) g s t 0).2
    rw [hzero]
    exact ⟨by omega,hz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  have hc := rimBridgeTrace_card (G:=G) (by omega) g hg s t
  rw [← hc]
  exact disjoint_rim_bridge_trace_odd hG B hp hs ht hM hn g hg hga hz0
    (by rw [hc]; exact hcard)
    (fun w hw hadj hadj' => Set.disjoint_left.mp hdis ⟨hadj,hw⟩ ⟨hadj',hw⟩)

/-- Equal parities of the two contact sets force a rim vertex adjacent to both
`s` and `t`, provided the union contains three or more contacts. -/
theorem rim_contacts_intersect_of_equal_parity {H : Set V} {s t : V}
    (hG : EvenHoleFree G) (hH : IsHole G H)
    (B : InducedPath G s t) (hp : 1 ≤ B.length)
    (hs : s∉H) (ht : t∉H) (hM : B.interior ⊆ antineighborhood G H)
    (hcard : 3 ≤ (supportIn G H s ∪ supportIn G H t).ncard)
    (hpar : (supportIn G H s).ncard%2=(supportIn G H t).ncard%2) :
    ∃ z∈H, G.Adj s z ∧ G.Adj t z := by
  classical
  by_contra h
  have hd : Disjoint (supportIn G H s) (supportIn G H t) :=
    Set.disjoint_left.mpr (fun z hz hz' => h ⟨z,hz.2,hz.1,hz'.1⟩)
  have hodd := disjoint_rim_contacts_odd hG hH B hp hs ht hM hcard hd
  rw [Set.ncard_union_eq hd] at hodd
  omega

end EvenHoleFreeGraphs
