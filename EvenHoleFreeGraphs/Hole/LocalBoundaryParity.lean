module

public import EvenHoleFreeGraphs.Hole.DeeperComponents

/-! Parity of the deeper boundary at a pivot. For a pivot residual component
of a hat rim, the deeper boundary is the set of contacts of deeper components
lying in the antineighbourhood outside the pivot residual, or in leaf class one.
The lemmas here show:

* each deeper boundary vertex is adjacent to one of the two pivots `y`, `k`;
* an even pivot leaf misses every residual vertex outside the hat rim and every
  odd-class leaf;
* connectors from a selected attachment to an even pivot leaf are odd;
* a path through a deeper component can be prepended with the pivot, provided
  its terminal even leaf misses the pivot;
* a boundary vertex seeing exactly one selected attachment cannot see the pivot. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The contacts of `D` lying in the antineighbourhood outside the pivot residual, or in leaf class one. -/
def HatRim.deeperBoundary {H : Set V} (R : HatRim G H)
    (y k : V) (D : Set V) : Set V :=
  {t | HasContact G t D ∧
    (t ∈ antineighborhood G H \ pivotResidual G H y k ∨ t ∈ R.leafClass 1)}

omit [Fintype V] in
/-- A deeper boundary vertex is adjacent to one of the two pivots `y`, `k`. -/
theorem HatRim.deeper_boundary_sees_side_local {H : Set V} (R : HatRim G H)
    {f y k : V} {C D : Set V} (E : PivotResidualComponent R f y k C)
    (hodd : Disjoint C (R.leafClass 1))
    (hDC : D ⊆ C)
    {t : V} (ht : t ∈ R.deeperBoundary y k D) :
    G.Adj t y ∨ G.Adj t k := by
  classical
  by_contra hn
  have hy : ¬ G.Adj t y := fun h => hn (Or.inl h)
  have hk : ¬ G.Adj t k := fun h => hn (Or.inr h)
  rcases ht.2 with hm|hx
  · exact hm.2 ⟨hm.1,hy,hk⟩
  · obtain ⟨d,hd,htd⟩ := ht.1
    exact R.odd_pivot_leaf_misses_component E hodd t ⟨hx,hy,hk⟩ d (hDC hd) htd

/-- An even pivot leaf misses any residual vertex outside R,
and all odd-class leaves. -/
theorem HatRim.even_pivot_leaf_misses_boundary {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {y k x t : V} (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hx : x ∈ R.pivotLeaves y k 0)
    (ht : t ∈ antineighborhood G H \ pivotResidual G H y k ∨ t ∈ R.leafClass 1) :
    ¬ G.Adj t x := by
  intro h
  rcases ht with hm|hq
  · exact hm.2 (R.even_leaf_support_residual hG c hy hk hx ⟨h.symm,hm.1⟩)
  · exact R.odd_leaf_anticomplete hG c t hq x (Or.inr hx.1) h

/-- Both selected attachments have even rim closures to an even
pivot leaf. Both closures avoid the odd leaf base. Consequently
every eligible connector is odd, even if its interior contains
odd-class leaves as well as residual vertices. -/
theorem HatRim.pivot_side_to_even_leaf_odd_of_exterior {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {y k a x : V} (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (ha : a=y ∨ a=k) (hx : x ∈ R.pivotLeaves y k 0)
    (P : InducedPath G a x) (hp : 1 ≤ P.length)
    (hP : P.interior ⊆ antineighborhood G H ∪ R.leafClass 1) :
    P.length%2=1 := by
  rcases ha with rfl|rfl
  · have h := R.hat_leaf_exterior_parity hG c hy hx.1
      (fun h => hx.2.1 h.symm) P (by simpa using hP)
    omega
  · obtain ⟨Q,hQL,hQI⟩ := P.exists_reverse_with_interior
    have h := R.leaf_common_closure_odd hG c (by decide : 0≠1)
      hx.1 (Or.inr hk.1) Q (by omega)
      (fun z hz => (hP (hQI hz)).elim (fun hm => Or.inl (Or.inl hm)) Or.inr)
    omega

/-- A common extension lemma for a path through a deeper component:
if the initial endpoint sees f, then one may prepend f, provided
the terminal even leaf misses it. Every new interior vertex is
in M or the initial endpoint. -/
theorem HatRim.deeper_path_prepend_pivot {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {f y k t x : V} {D : Set V}
    (hD : DeeperComponent G H f y k D)
    (hf : f ∈ antineighborhood G H) (hfy : G.Adj f y)
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (_ht : t ∈ R.deeperBoundary y k D) (hx : x ∈ R.pivotLeaves y k 0)
    (htf : G.Adj f t) (P : InducedPath G t x) (hp : 1 ≤ P.length)
    (hP : P.interior ⊆ D) :
    ∃ Q : InducedPath G f x, Q.length=P.length+1 ∧
      Q.interior ⊆ insert t D := by
  have hfx : ¬ G.Adj f x := by
    intro h
    exact (R.even_leaf_support_residual hG c hy hk hx ⟨h.symm,hf⟩).2.1 hfy
  have hfD : f ∉ D := fun h => (hD.subset h).1.2.1 hfy
  have hne : f≠x := by
    intro he
    obtain ⟨a,ha⟩ := R.leafClass_subset_X 0 hx.1
    exact hf.2 a ha.2.1 (he.symm ▸ (ha.2.2 a ha.2.1).2 rfl)
  obtain ⟨Q,hQL,hQI,_⟩ := P.prepend_through_region hp htf hne hfD hfx
    (fun z hz => (hD.subset hz).2) hP
  exact ⟨Q,hQL,hQI⟩

/-- A vertex of the deeper boundary seeing exactly one selected
attachment cannot see the pivot. Compare the direct prefix a--t
and the detour a'--f--t to the same boundary-to-even-leaf path.
Both extended paths must be odd, but their lengths differ by one.
The exterior parity rule treats residual and odd-leaf contacts alike.

Manuscript statement: `lem:exclusive-boundary`.
-/
theorem HatRim.exclusive_boundary_misses_pivot {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H)
    {f y k t x : V} {D : Set V}
    (hD : DeeperComponent G H f y k D)
    (hf : f ∈ antineighborhood G H)
    (hy : y ∈ originalY G H) (hk : k ∈ R.largeClass 1)
    (hfy : G.Adj f y) (hfk : G.Adj f k)
    (ht : t ∈ R.deeperBoundary y k D)
    (hx : x ∈ R.pivotLeaves y k 0) (hxD : HasContact G x D)
    (hex : (G.Adj t y ∧ ¬ G.Adj t k) ∨ (G.Adj t k ∧ ¬ G.Adj t y)) :
    ¬ G.Adj f t := by
  intro hft
  have htx := R.even_pivot_leaf_misses_boundary hG c hy hk hx ht.2
  have hxt : x≠t := by
    rcases ht.2 with hm|hq
    · intro he
      obtain ⟨a,ha⟩ := R.leafClass_subset_X 0 hx.1
      exact hm.1.2 a ha.2.1 (he ▸ (ha.2.2 a ha.2.1).2 rfl)
    · exact fun he => Set.disjoint_left.mp R.leafClass_disjoint hx.1 (he.symm ▸ hq)
  obtain ⟨P,hP⟩ := exists_inducedPath_through hD.connected ht.1 hxD
  have hp := P.two_le_length hxt.symm htx
  obtain ⟨Q,hQL,hQI⟩ := R.deeper_path_prepend_pivot hG c hD hf hfy hy hk ht hx hft P (by omega) hP
  have hside (a : V) (ha : a=y ∨ a=k) :
      a ∉ antineighborhood G H ∧ a ∉ R.leafClass 0 ∧ a ∉ R.leafClass 1 := by
    rcases ha with rfl|rfl
    · exact ⟨fun h => Set.disjoint_left.mp originalY_disjoint h hy,
        fun h => originalX_not_Y (R.leafClass_subset_X 0 h) hy,
        fun h => originalX_not_Y (R.leafClass_subset_X 1 h) hy⟩
    · exact ⟨fun h => Set.disjoint_left.mp originalK_disjoint h hk.1,
        fun h => originalX_not_K (R.leafClass_subset_X 0 h) hk.1,
        fun h => originalX_not_K (R.leafClass_subset_X 1 h) hk.1⟩
  have hxmiss (a : V) (ha : a=y ∨ a=k) : ¬ G.Adj a x := by
    rcases ha with rfl|rfl
    · exact fun h => hx.2.1 h.symm
    · exact fun h => hx.2.2 h.symm
  have hDmiss (a : V) (ha : a=y ∨ a=k) (d : V) (hd : d ∈ D) :
      ¬ G.Adj a d := by
    rcases ha with rfl|rfl
    · exact fun h => (hD.subset hd).1.2.1 h.symm
    · exact fun h => (hD.subset hd).1.2.2 h.symm
  have htOutside (a : V) (ha : a=y ∨ a=k) : t≠a := by
    intro he
    rcases ht.2 with hm|hq
    · exact (hside a ha).1 (he ▸ hm.1)
    · exact (hside a ha).2.2 (he ▸ hq)
  have extend (a : V) (ha : a=y ∨ a=k) (hat : G.Adj a t) :
      ∃ A : InducedPath G a x, A.length=P.length+1 ∧
        A.interior ⊆ insert t D := by
    obtain ⟨A,hAL,hAI,_⟩ := P.prepend_through_region (by omega) hat
      (fun he => (hside a ha).2.1 (he.symm ▸ hx.1))
      (fun h => (hside a ha).1 (hD.subset h).1.1)
      (hxmiss a ha) (hDmiss a ha) hP
    exact ⟨A,hAL,hAI⟩
  have extend₂ (a : V) (ha : a=y ∨ a=k)
      (hat : ¬ G.Adj a t) (haf : G.Adj a f) :
      ∃ A : InducedPath G a x, A.length=Q.length+1 ∧
        A.interior ⊆ insert f (insert t D) := by
    obtain ⟨A,hAL,hAI,_⟩ := Q.prepend_through_region (by omega) haf
      (fun he => (hside a ha).2.1 (he.symm ▸ hx.1))
      (by
        rintro (he|he)
        · exact htOutside a ha he.symm
        · exact (hside a ha).1 (hD.subset he).1.1)
      (hxmiss a ha)
      (by
        rintro z (he|he)
        · exact he.symm ▸ hat
        · exact hDmiss a ha z he) hQI
    exact ⟨A,hAL,hAI⟩
  -- Both prefixes lie in the same permitted exterior region.
  -- This includes an odd leaf at t without any additional case.
  have hin : insert t D ⊆ antineighborhood G H ∪ R.leafClass 1 := by
    rintro z (he|he)
    · have ht' : t ∈ antineighborhood G H ∪ R.leafClass 1 :=
        ht.2.elim (fun hm => Or.inl hm.1) Or.inr
      exact he.symm ▸ ht'
    · exact Or.inl (hD.subset he).1.1
  have hin₂ : insert f (insert t D) ⊆ antineighborhood G H ∪ R.leafClass 1 :=
    fun _ h => h.elim (fun he => Or.inl (he.symm ▸ hf)) (fun hz => hin hz)
  -- Direct prefix through the visible side and one-edge-longer
  -- detour through f from the missed side.
  have compare (a b : V) (ha : a=y ∨ a=k) (hb : b=y ∨ b=k)
      (hat : G.Adj a t) (hbt : ¬ G.Adj b t) (hbf : G.Adj b f) : False := by
    obtain ⟨A,hAL,hAI⟩ := extend a ha hat
    obtain ⟨B,hBL,hBI⟩ := extend₂ b hb hbt hbf
    have hA := R.pivot_side_to_even_leaf_odd_of_exterior hG c hy hk ha hx A
      (by omega) (hAI.trans hin)
    have hB := R.pivot_side_to_even_leaf_odd_of_exterior hG c hy hk hb hx B
      (by omega) (hBI.trans hin₂)
    omega
  rcases hex with hex|hex
  · exact compare y k (Or.inl rfl) (Or.inr rfl) hex.1.symm
      (fun h => hex.2 h.symm) hfk.symm
  · exact compare k y (Or.inr rfl) (Or.inl rfl) hex.1.symm
      (fun h => hex.2 h.symm) hfy.symm

end EvenHoleFreeGraphs
