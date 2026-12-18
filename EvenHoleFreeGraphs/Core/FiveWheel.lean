module

public import EvenHoleFreeGraphs.Core.FiveWheelObstruction
public import EvenHoleFreeGraphs.Core.Removable
public import EvenHoleFreeGraphs.Core.PathIntervals
public import EvenHoleFreeGraphs.Core.PathParity
public import EvenHoleFreeGraphs.Core.ClosingPathParity
public import EvenHoleFreeGraphs.Core.PathReversal

/-! Minimal four-contact regions and the opposite-parity exclusion of five-wheel
contacts (manuscript `lem:five-wheel`). -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A labelled pentagon in the open neighbourhood of a vertex.
The label order is cyclic, but can be changed by a dihedral symmetry. -/
structure FiveWheelFrame (G : SimpleGraph V) (a : V) where
  vertex : Fin 5 ↪ V
  adjacent : ∀ i, G.Adj a (vertex i)
  adj_iff : ∀ i j, G.Adj (vertex i) (vertex j) ↔ (SimpleGraph.cycleGraph 5).Adj i j

namespace FiveWheelFrame

variable {a : V} (F : FiveWheelFrame G a)

omit [Fintype V] in
/-- Rim vertices lie outside any set `S` in the antineighbourhood of the centre. -/
theorem outside_residual {S : Set V}
    (hS : S ⊆ antineighborhood G ({a} : Set V)) (i : Fin 5) :
    F.vertex i ∉ S := fun h => (hS h).2 a rfl (F.adjacent i).symm

omit [Fintype V] in
/-- Two distinct rim contacts of one residual vertex are adjacent in the pentagon
(square exclusion). -/
theorem residual_contact_clique (hG : EvenHoleFree G) {S : Set V}
    (hS : S ⊆ antineighborhood G ({a} : Set V)) {x : V} (hx : x ∈ S)
    {i j : Fin 5} (hne : i ≠ j)
    (hi : G.Adj x (F.vertex i)) (hj : G.Adj x (F.vertex j)) :
    (SimpleGraph.cycleGraph 5).Adj i j := by
  apply (F.adj_iff i j).1
  by_contra hn
  exact squareFree_of_evenHoleFree hG a (F.vertex i) x (F.vertex j)
    (fun h => (hS hx).1 h.symm) (fun h => hne (F.vertex.injective h))
    (F.adjacent i) hi.symm hj (F.adjacent j).symm
    (fun h => (hS hx).2 a rfl h.symm) hn

omit [Fintype V] in
/-- Path-contact rule. If the non-adjacent rim labels `i` and `j` both contact a
cut-connected residual set `S`, then `k` or `l` contacts `S`, where `i k l j` is an
induced path in the pentagon. -/
theorem path_contact_rule (hG : EvenHoleFree G) {S : Set V}
    (hS : S ⊆ antineighborhood G ({a} : Set V)) (hSC : CutConnected G S)
    {i j k l : Fin 5}
    (hne : i ≠ j) (hij : ¬ (SimpleGraph.cycleGraph 5).Adj i j)
    (hik : (SimpleGraph.cycleGraph 5).Adj i k)
    (hkl : (SimpleGraph.cycleGraph 5).Adj k l)
    (hlj : (SimpleGraph.cycleGraph 5).Adj l j)
    (hil : ¬ (SimpleGraph.cycleGraph 5).Adj i l)
    (hjk : ¬ (SimpleGraph.cycleGraph 5).Adj j k)
    (hi : HasContact G (F.vertex i) S) (hj : HasContact G (F.vertex j) S) :
    HasContact G (F.vertex k) S ∨ HasContact G (F.vertex l) S := by
  classical
  by_contra hn
  have hnoK : ¬ HasContact G (F.vertex k) S := fun h => hn (Or.inl h)
  have hnoL : ¬ HasContact G (F.vertex l) S := fun h => hn (Or.inr h)
  have hne' : F.vertex i ≠ F.vertex j := fun h => hne (F.vertex.injective h)
  have hn' : ¬ G.Adj (F.vertex i) (F.vertex j) :=
    fun h => hij ((F.adj_iff i j).1 h)
  obtain ⟨P,hP⟩ := exists_inducedPath_through hSC hi hj
  have hP2 := P.two_le_length hne' hn'
  have hhub := inducedPath_sector_odd hG P (by omega)
    (F.adjacent i).symm (F.adjacent j)
    (fun h => (hS (hP h)).1 rfl)
    (fun z hz h => (hS (hP hz)).2 a rfl h.symm)
  have hik' := (F.adj_iff i k).2 hik
  have hkl' := (F.adj_iff k l).2 hkl
  have hlj' := (F.adj_iff l j).2 hlj
  have hil' : ¬ G.Adj (F.vertex i) (F.vertex l) := fun h => hil ((F.adj_iff i l).1 h)
  have hjk' : ¬ G.Adj (F.vertex j) (F.vertex k) := fun h => hjk ((F.adj_iff j k).1 h)
  have outside (q : Fin 5) (hqi : F.vertex q ≠ F.vertex i)
      (hqj : F.vertex q ≠ F.vertex j) : F.vertex q ∉ P.support := by
    intro h
    rcases P.support_endpoint_or_interior h with he | he | he
    · exact hqi he
    · exact hqj he
    · exact F.outside_residual hS q (hP he)
  have hkout := outside k hik'.ne.symm (fun h => hn' (h ▸ hik'))
  have hlout := outside l (fun h => hn' (h ▸ hlj')) hlj'.ne
  have hkcontact (z : V) (hz : z ∈ P.support) :
      G.Adj z (F.vertex k) ↔ z = F.vertex i := by
    constructor
    · intro h
      rcases P.support_endpoint_or_interior hz with he | he | he
      · exact he
      · exact False.elim (hjk' (he ▸ h))
      · exact False.elim (hnoK ⟨z,hP he,h.symm⟩)
    · rintro rfl
      exact hik'
  have hlcontact (z : V) (hz : z ∈ P.support) :
      G.Adj z (F.vertex l) ↔ z = F.vertex j := by
    constructor
    · intro h
      rcases P.support_endpoint_or_interior hz with he | he | he
      · exact False.elim (hil' (he ▸ h))
      · exact he
      · exact False.elim (hnoL ⟨z,hP he,h.symm⟩)
    · rintro rfl
      exact hlj'.symm
  have hrim := path_odd_closure_even hG P (by omega)
    hkl' hkout hlout hkcontact hlcontact
  omega

/-- The rim labels that contact a region `S`. -/
noncomputable def labels (S : Set V) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun i => HasContact G (F.vertex i) S)

omit [Fintype V] in
/-- Membership in `labels` is contact. -/
theorem mem_labels {S : Set V} {i : Fin 5} :
    i ∈ F.labels S ↔ HasContact G (F.vertex i) S := by
  classical
  simp [labels]

omit [Fintype V] in
/-- Enlarging a region cannot lose labels. -/
theorem labels_mono {S T : Set V} (h : S ⊆ T) :
    F.labels S ⊆ F.labels T := by
  intro i hi
  obtain ⟨x,hx,ha⟩ := F.mem_labels.mp hi
  exact F.mem_labels.mpr ⟨x,h hx,ha⟩

/-- `S` is minimal with four labels: every cut-connected subset of `S` with
four labels equals `S`. -/
def MinimalFour (S : Set V) : Prop :=
  ∀ T : Set V, T ⊆ S → CutConnected G T →
    4 ≤ (F.labels T).card → T = S

/-- A cut-connected region with four labels contains a minimal such region. -/
theorem exists_minimal_four {E : Set V} (hE : CutConnected G E)
    (hcard : 4 ≤ (F.labels E).card) :
    ∃ S : Set V, S ⊆ E ∧ CutConnected G S ∧
      4 ≤ (F.labels S).card ∧ F.MinimalFour S := by
  classical
  let P (n : ℕ) : Prop := ∃ S : Set V, S ⊆ E ∧ CutConnected G S ∧
    4 ≤ (F.labels S).card ∧ S.ncard = n
  have hex : ∃ n, P n := ⟨E.ncard,E,Set.Subset.rfl,hE,hcard,rfl⟩
  obtain ⟨S,hSE,hSC,hSK,hcard'⟩ := Nat.find_spec hex
  refine ⟨S,hSE,hSC,hSK,?_⟩
  intro T hTS hTC hTK
  by_contra hn
  have hlt := Set.ncard_lt_ncard (show T ⊂ S from
    ⟨hTS,fun h => hn (Set.Subset.antisymm hTS h)⟩) (Set.toFinite _)
  have hle := Nat.find_min' hex
    (show P T.ncard from ⟨T,hTS.trans hSE,hTC,hTK,rfl⟩)
  omega

/-- Labels that contact `S` only through `x`. -/
noncomputable def privateLabels (S : Set V) (x : V) : Finset (Fin 5) :=
  F.labels S \ F.labels (S \ ({x} : Set V))

omit [Fintype V] in
/-- If removing `x` keeps `S` cut-connected, then `x` has at least `|labels S| - 3`
private labels, since minimality leaves `S \ {x}` with fewer than four labels. -/
theorem privateLabels_card {S : Set V} (hmin : F.MinimalFour S)
    {x : V} (hx : x∈S) (hc : CutConnected G (S \ ({x} : Set V))) :
    (F.labels S).card ≤ (F.privateLabels S x).card + 3 := by
  have hn : (F.labels (S \ ({x} : Set V))).card < 4 := by
    by_contra h
    have he := hmin _ Set.sdiff_subset hc (by omega)
    have hm : x∈S \ ({x} : Set V) := he.symm ▸ hx
    exact hm.2 rfl
  have hsum := Finset.card_sdiff_add_card_eq_card
    (F.labels_mono (show S \ ({x} : Set V) ⊆ S from Set.sdiff_subset))
  change (F.privateLabels S x).card + _ = _ at hsum
  omega

omit [Fintype V] in
/-- A private label of `x` is an edge to `x` with no other contact in `S`. -/
theorem private_data {S : Set V} {x : V} {i : Fin 5}
    (hi : i∈F.privateLabels S x) :
    G.Adj (F.vertex i) x ∧ ∀ y∈S, G.Adj (F.vertex i) y → y=x := by
  classical
  obtain ⟨hS,hno⟩ := Finset.mem_sdiff.mp hi
  have huniq (y : V) (hy : y∈S) (ha : G.Adj (F.vertex i) y) : y=x := by
    by_contra hn
    exact hno (F.mem_labels.mpr ⟨y,⟨hy,hn⟩,ha⟩)
  obtain ⟨y,hy,ha⟩ := F.mem_labels.mp hS
  exact ⟨huniq y hy ha ▸ ha,huniq⟩

omit [Fintype V] in
/-- Private labels of distinct vertices are disjoint. -/
theorem private_disjoint {S : Set V} {x y : V}
    (_hx : x∈S) (hy : y∈S) (hxy : x≠y) :
    Disjoint (F.privateLabels S x) (F.privateLabels S y) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hxy ((F.private_data hi).2 y hy (F.private_data hj).1).symm

omit [Fintype V] in
/-- Two private labels of one vertex are adjacent in the pentagon. -/
theorem private_clique (hG : EvenHoleFree G) {S : Set V}
    (hSE : S⊆antineighborhood G ({a} : Set V)) {x : V} (hx : x∈S)
    {i j : Fin 5} (hi : i∈F.privateLabels S x)
    (hj : j∈F.privateLabels S x) (hne : i≠j) :
    (SimpleGraph.cycleGraph 5).Adj i j :=
  F.residual_contact_clique hG hSE hx hne
    (F.private_data hi).1.symm (F.private_data hj).1.symm

/-- A minimal four-terminal connector has at least two vertices:
a single residual vertex can contact at most two pentagon vertices. -/
theorem exists_two_vertices (hG : EvenHoleFree G) {S : Set V}
    (hSE : S⊆antineighborhood G ({a} : Set V))
    (hc : 4 ≤ (F.labels S).card) :
    ∃ x∈S, ∃ y∈S, x≠y := by
  classical
  have hne : (F.labels S).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hne
  obtain ⟨x,hx,_⟩ := F.mem_labels.mp hi
  by_contra hn
  have hs (y : V) (hy : y∈S) : y=x := by
    by_contra h
    exact hn ⟨x,hx,y,hy,fun he => h he.symm⟩
  have hcl (i j : Fin 5) (hi : i∈F.labels S) (hj : j∈F.labels S)
      (hij : i≠j) : (SimpleGraph.cycleGraph 5).Adj i j := by
    obtain ⟨u,hu,ha⟩ := F.mem_labels.mp hi
    obtain ⟨v,hv,hb⟩ := F.mem_labels.mp hj
    exact F.residual_contact_clique hG hSE hx hij
      (hs u hu ▸ ha.symm) (hs v hv ▸ hb.symm)
  have hcard : 1<((F.labels S).erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp hcard
  have hj' := Finset.mem_erase.mp hj
  have hk' := Finset.mem_erase.mp hk
  have htriangle : ∀ i j k : Fin 5,
      (SimpleGraph.cycleGraph 5).Adj i j →
      (SimpleGraph.cycleGraph 5).Adj i k →
      ¬ (SimpleGraph.cycleGraph 5).Adj j k := by decide
  exact htriangle i j k
    (hcl i j hi hj'.2 hj'.1.symm)
    (hcl i k hi hk'.2 hk'.1.symm)
    (hcl j k hj'.2 hk'.2 hjk)

/-- The ten dihedral symmetries of the pentagon, checked directly
on Fin 5. All finite label certificates below use kernel decide. -/
def dihedral (r : Fin 5) (e : Bool) (i : Fin 5) : Fin 5 :=
  if e then r-i else r+i

/-- Each dihedral symmetry is injective on `Fin 5`. -/
theorem dihedral_inj (r : Fin 5) (e : Bool) : Function.Injective (dihedral r e) := by
  have h : ∀ (r : Fin 5) (e : Bool) (i j : Fin 5),
      dihedral r e i=dihedral r e j → i=j := by decide
  exact fun _ _ => h r e _ _

/-- Each dihedral symmetry is surjective on `Fin 5`. -/
theorem dihedral_surj (r : Fin 5) (e : Bool) : Function.Surjective (dihedral r e) := by
  have h : ∀ (r : Fin 5) (e : Bool) (j : Fin 5), ∃ i, dihedral r e i=j := by decide
  exact h r e

/-- Dihedral symmetries preserve pentagon adjacency. -/
theorem dihedral_adj (r : Fin 5) (e : Bool) (i j : Fin 5) :
    (SimpleGraph.cycleGraph 5).Adj (dihedral r e i) (dihedral r e j) ↔
      (SimpleGraph.cycleGraph 5).Adj i j := by
  have h : ∀ (r : Fin 5) (e : Bool) (i j : Fin 5),
      (SimpleGraph.cycleGraph 5).Adj (dihedral r e i) (dihedral r e j) ↔
        (SimpleGraph.cycleGraph 5).Adj i j := by decide
  exact h r e i j

/-- The frame obtained by relabelling the rim by `dihedral r e`. -/
def relabel (r : Fin 5) (e : Bool) : FiveWheelFrame G a where
  vertex := ⟨fun i => F.vertex (dihedral r e i),F.vertex.injective.comp (dihedral_inj r e)⟩
  adjacent := fun _i => F.adjacent _
  adj_iff := fun i j => (F.adj_iff _ _).trans (dihedral_adj r e i j)

omit [Fintype V] in
/-- Relabelling preserves the number of labels of a region. -/
theorem relabel_card (r : Fin 5) (e : Bool) (S : Set V) :
    ((F.relabel r e).labels S).card=(F.labels S).card := by
  apply Finset.card_bij (fun i _ => dihedral r e i)
  · intro i hi
    exact F.mem_labels.mpr ((F.relabel r e).mem_labels.mp hi)
  · intro i hi j hj h
    exact dihedral_inj r e h
  · intro j hj
    obtain ⟨i,hi⟩ := dihedral_surj r e j
    refine ⟨i,(F.relabel r e).mem_labels.mpr ?_,hi⟩
    change HasContact G (F.vertex (dihedral r e i)) S
    rw [hi]
    exact F.mem_labels.mp hj

omit [Fintype V] in
/-- Relabelling preserves minimality. -/
theorem relabel_minimal {S : Set V} (h : F.MinimalFour S) (r : Fin 5) (e : Bool) :
    (F.relabel r e).MinimalFour S := by
  intro T hTS hTC hcard
  rw [F.relabel_card] at hcard
  exact h T hTS hTC hcard

/-- Two disjoint edges of the pentagon can be put at 01 and 34. -/
theorem dihedral_two_edges :
    ∀ i j k l : Fin 5,
      (SimpleGraph.cycleGraph 5).Adj i j →
      (SimpleGraph.cycleGraph 5).Adj k l →
      i≠k → i≠l → j≠k → j≠l →
      ∃ (r : Fin 5) (e : Bool),
        (dihedral r e 0=i ∧ dihedral r e 1=j ∨
          dihedral r e 0=j ∧ dihedral r e 1=i) ∧
        (dihedral r e 3=k ∧ dihedral r e 4=l ∨
          dihedral r e 3=l ∧ dihedral r e 4=k) := by decide

/-- A private contact, expressed without finite-set bookkeeping. -/
def PrivateAt (S : Set V) (i : Fin 5) (x : V) : Prop :=
  G.Adj (F.vertex i) x ∧ ∀ y∈S, G.Adj (F.vertex i) y → y=x

omit [Fintype V] in
/-- A private label in the `privateLabels` sense gives `PrivateAt`. -/
theorem privateAt_of_label {S : Set V} {x : V} {i : Fin 5}
    (hi : i∈F.privateLabels S x) : F.PrivateAt S i x :=
  F.private_data hi

omit [Fintype V] in
/-- In the five-contact case every removable vertex loses at
least two labels. There cannot be three such vertices. -/
theorem only_two_removable_five {S : Set V} (hmin : F.MinimalFour S)
    (hfive : (F.labels S).card=5) {x y : V}
    (hx : x∈S) (hy : y∈S) (hxy : x≠y)
    (hxc : CutConnected G (S \ ({x} : Set V)))
    (hyc : CutConnected G (S \ ({y} : Set V))) :
    ∀ z∈S, CutConnected G (S \ ({z} : Set V)) → z=x ∨ z=y := by
  intro z hz hzc
  by_contra hn
  have hzx : z≠x := fun h => hn (Or.inl h)
  have hzy : z≠y := fun h => hn (Or.inr h)
  let A := F.privateLabels S x
  let B := F.privateLabels S y
  let C := F.privateLabels S z
  have hA : 2≤A.card := by
    have h : (F.labels S).card ≤ A.card + 3 := F.privateLabels_card hmin hx hxc
    omega
  have hB : 2≤B.card := by
    have h : (F.labels S).card ≤ B.card + 3 := F.privateLabels_card hmin hy hyc
    omega
  have hC : 2≤C.card := by
    have h : (F.labels S).card ≤ C.card + 3 := F.privateLabels_card hmin hz hzc
    omega
  have hdAB : Disjoint A B := F.private_disjoint hx hy hxy
  have hdAC : Disjoint A C := F.private_disjoint hx hz hzx.symm
  have hdBC : Disjoint B C := F.private_disjoint hy hz hzy.symm
  have hd : Disjoint (A∪B) C := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.disjoint_left.mp hdAC hi hj
    · exact Finset.disjoint_left.mp hdBC hi hj
  have hcard := Finset.card_le_univ ((A∪B)∪C)
  rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hdAB] at hcard
  have hfive' : Fintype.card (Fin 5)=5 := by simp
  omega

/-- With all five labels contacted, relabel so that labels 0 and 1 are private
to the initial endpoint `x` and label 4 is private to the other endpoint `y`. -/
theorem normalize_five (hG : EvenHoleFree G) {S : Set V}
    (hSE : S⊆antineighborhood G ({a} : Set V))
    (hSC : CutConnected G S) (hmin : F.MinimalFour S)
    (hfive : (F.labels S).card=5) :
    ∃ (F' : FiveWheelFrame G a) (x y : V) (P : InducedPath G x y),
      x≠y ∧ P.support=S ∧
      F'.PrivateAt S 0 x ∧ F'.PrivateAt S 1 x ∧
      F'.PrivateAt S 4 y := by
  obtain ⟨u,hu,v,hv,huv⟩ := F.exists_two_vertices hG hSE (by omega)
  obtain ⟨x,hx,y,hy,hxy,hxc,hyc⟩ := hSC.exists_two_removable hu hv huv
  obtain ⟨P,hP⟩ := hSC.path_of_only_two_removable hx hy
    (F.only_two_removable_five hmin hfive hx hy hxy hxc hyc)
  have hAx : 1<(F.privateLabels S x).card := by
    have := F.privateLabels_card hmin hx hxc
    omega
  have hAy : 1<(F.privateLabels S y).card := by
    have := F.privateLabels_card hmin hy hyc
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hAx
  obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp hAy
  have hd := F.private_disjoint hx hy hxy
  have hne (p q : Fin 5) (hp : p∈F.privateLabels S x)
      (hq : q∈F.privateLabels S y) : p≠q :=
    fun h => Finset.disjoint_left.mp hd hp (h.symm ▸ hq)
  obtain ⟨r,e,h₀₁,h₃₄⟩ := dihedral_two_edges i j k l
    (F.private_clique hG hSE hx hi hj hij) (F.private_clique hG hSE hy hk hl hkl)
    (hne i k hi hk) (hne i l hi hl) (hne j k hj hk) (hne j l hj hl)
  let F' := F.relabel r e
  have hpriv (t p : Fin 5) (z : V) (he : dihedral r e t=p)
      (hp : p∈F.privateLabels S z) : F'.PrivateAt S t z := by
    change F.PrivateAt S (dihedral r e t) z
    rw [he]
    exact F.privateAt_of_label hp
  refine ⟨F',x,y,P,hxy,hP,?_,?_,?_⟩
  · rcases h₀₁ with h | h
    · exact hpriv 0 i x h.1 hi
    · exact hpriv 0 j x h.1 hj
  · rcases h₀₁ with h | h
    · exact hpriv 1 j x h.2 hj
    · exact hpriv 1 i x h.2 hi
  · rcases h₃₄ with h | h
    · exact hpriv 4 l y h.2 hl
    · exact hpriv 4 k y h.2 hk

omit [Fintype V] in
/-- When label 2 is the missing contact, every removable vertex
has private label 0 or 4. Losing just label 1 or just label 3
would violate the opposite-parity path-contact rule. -/
theorem private_outer_four (hG : EvenHoleFree G) {S : Set V}
    (hSE : S⊆antineighborhood G ({a} : Set V))
    (hmin : F.MinimalFour S) (hfour : (F.labels S).card=4)
    (h2 : ¬ HasContact G (F.vertex 2) S)
    (hothers : ∀ i : Fin 5, i≠2 → HasContact G (F.vertex i) S)
    {x : V} (hx : x∈S) (hxc : CutConnected G (S \ ({x} : Set V))) :
    0∈F.privateLabels S x ∨ 4∈F.privateLabels S x := by
  classical
  by_contra hn
  let T := S \ ({x} : Set V)
  have hkeep (i : Fin 5) (hi : i≠2) (hno : i∉F.privateLabels S x) :
      HasContact G (F.vertex i) T := by
    apply F.mem_labels.mp
    by_contra h
    exact hno (Finset.mem_sdiff.mpr ⟨F.mem_labels.mpr (hothers i hi),h⟩)
  have h0 := hkeep 0 (by decide) (fun h => hn (Or.inl h))
  have h4 := hkeep 4 (by decide) (fun h => hn (Or.inr h))
  have hcard := F.privateLabels_card hmin hx hxc
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(F.privateLabels S x).card by omega)
  have h2T : ¬ HasContact G (F.vertex 2) T := by
    rintro ⟨z,hz,ha⟩
    exact h2 ⟨z,hz.1,ha⟩
  have hTS : T⊆antineighborhood G ({a} : Set V) := Set.sdiff_subset.trans hSE
  fin_cases i
  · exact hn (Or.inl hi)
  · have h3no : 3∉F.privateLabels S x :=
      fun h => (show ¬ (SimpleGraph.cycleGraph 5).Adj (1 : Fin 5) 3 by decide)
        (F.private_clique hG hSE hx hi h (by decide))
    have h3 := hkeep 3 (by decide) h3no
    have h1T : ¬ HasContact G (F.vertex 1) T :=
      fun h => (Finset.mem_sdiff.mp hi).2 (F.mem_labels.mpr h)
    exact (F.path_contact_rule hG hTS hxc (i := 0) (j := 3) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h0 h3).elim h1T h2T
  · exact h2 (F.mem_labels.mp (Finset.mem_sdiff.mp hi).1)
  · have h1no : 1∉F.privateLabels S x :=
      fun h => (show ¬ (SimpleGraph.cycleGraph 5).Adj (3 : Fin 5) 1 by decide)
        (F.private_clique hG hSE hx hi h (by decide))
    have h1 := hkeep 1 (by decide) h1no
    have h3T : ¬ HasContact G (F.vertex 3) T :=
      fun h => (Finset.mem_sdiff.mp hi).2 (F.mem_labels.mpr h)
    exact (F.path_contact_rule hG hTS hxc (i := 4) (j := 1) (k := 3) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h4 h1).elim h3T h2T
  · exact hn (Or.inr hi)

/-- In the normalized four-contact case the entire minimal
connector is a path, with private labels 0 and 4 at its ends. -/
theorem normalize_four_missing_two (hG : EvenHoleFree G) {S : Set V}
    (hSE : S⊆antineighborhood G ({a} : Set V)) (hSC : CutConnected G S)
    (hmin : F.MinimalFour S) (hfour : (F.labels S).card=4)
    (h2 : ¬ HasContact G (F.vertex 2) S)
    (hothers : ∀ i : Fin 5, i≠2 → HasContact G (F.vertex i) S) :
    ∃ (x y : V) (P : InducedPath G x y), x≠y ∧ P.support=S ∧
      F.PrivateAt S 0 x ∧ F.PrivateAt S 4 y := by
  obtain ⟨u,hu,v,hv,huv⟩ := F.exists_two_vertices hG hSE (by omega)
  obtain ⟨x,hx,y,hy,hxy,hxc,hyc⟩ := hSC.exists_two_removable hu hv huv
  have hpriv (z : V) (hz : z∈S) (hzc : CutConnected G (S \ ({z} : Set V))) :
      0∈F.privateLabels S z ∨ 4∈F.privateLabels S z :=
    F.private_outer_four hG hSE hmin hfour h2 hothers hz hzc
  have hd := F.private_disjoint hx hy hxy
  have solve (x y : V) (hx : x∈S) (hy : y∈S) (hxy : x≠y)
      (h0 : 0∈F.privateLabels S x) (h4 : 4∈F.privateLabels S y) :
      ∃ (x y : V) (P : InducedPath G x y), x≠y ∧ P.support=S ∧
        F.PrivateAt S 0 x ∧ F.PrivateAt S 4 y := by
    have honly (z : V) (hz : z∈S) (hzc : CutConnected G (S \ ({z} : Set V))) :
        z=x ∨ z=y := by
      rcases hpriv z hz hzc with h | h
      · exact Or.inl ((F.private_data h0).2 z hz (F.private_data h).1)
      · exact Or.inr ((F.private_data h4).2 z hz (F.private_data h).1)
    obtain ⟨P,hP⟩ := hSC.path_of_only_two_removable hx hy honly
    exact ⟨x,y,P,hxy,hP,F.privateAt_of_label h0,F.privateAt_of_label h4⟩
  rcases hpriv x hx hxc with h | h <;> rcases hpriv y hy hyc with h' | h'
  · exact False.elim (Finset.disjoint_left.mp hd h h')
  · exact solve x y hx hy hxy h h'
  · exact solve y x hy hx hxy.symm h' h
  · exact False.elim (Finset.disjoint_left.mp hd h h')

/-- Four-contact normal form: after a relabelling, label 2 is the missing contact
and the minimal region is a path with private labels 0 and 4 at its ends. -/
theorem normalize_four (hG : EvenHoleFree G) {S : Set V}
    (hSE : S⊆antineighborhood G ({a} : Set V)) (hSC : CutConnected G S)
    (hmin : F.MinimalFour S) (hfour : (F.labels S).card=4) :
    ∃ (F' : FiveWheelFrame G a) (x y : V) (P : InducedPath G x y),
      x≠y ∧ P.support=S ∧ F'.PrivateAt S 0 x ∧ F'.PrivateAt S 4 y ∧
      (¬ HasContact G (F'.vertex 2) S) ∧
      (∀ i : Fin 5, i≠2 → HasContact G (F'.vertex i) S) := by
  classical
  have hmissing : ∃ i : Fin 5, i∉F.labels S := by
    by_contra hn
    have he : F.labels S=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hi
      exact hn ⟨i,hi⟩
    rw [he] at hfour
    simp at hfour
  obtain ⟨i,hi⟩ := hmissing
  have hothers (j : Fin 5) (hji : j≠i) : j∈F.labels S := by
    by_contra hj
    have hsub : F.labels S ⊆ Finset.univ \ ({i,j} : Finset (Fin 5)) := by
      intro k hk
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      exact h.elim (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hcard
    simp [hji.symm] at hcard
    omega
  have hrot : ∀ i : Fin 5, ∃ r : Fin 5, dihedral r false 2=i := by decide
  obtain ⟨r,hr⟩ := hrot i
  let F' := F.relabel r false
  have hfour' : (F'.labels S).card=4 := (F.relabel_card r false S).trans hfour
  have h2 : ¬ HasContact G (F'.vertex 2) S := by
    change ¬ HasContact G (F.vertex (dihedral r false 2)) S
    rw [hr]
    exact fun h => hi (F.mem_labels.mpr h)
  have hother (j : Fin 5) (hj : j≠2) : HasContact G (F'.vertex j) S := by
    change HasContact G (F.vertex (dihedral r false j)) S
    exact F.mem_labels.mp (hothers _ (fun h => hj (dihedral_inj r false (h.trans hr.symm))))
  obtain ⟨x,y,P,hxy,hP,h0,h4⟩ :=
    F'.normalize_four_missing_two hG hSE hSC (F.relabel_minimal hmin r false)
      hfour' h2 hother
  exact ⟨F',x,y,P,hxy,hP,h0,h4,h2,hother⟩

omit [Fintype V] in
/-- Private contacts give the exact endpoint incidence on a path. -/
theorem privateAt_contact_iff {S : Set V} {x z : V} {i : Fin 5}
    (h : F.PrivateAt S i x) (hz : z ∈ S) :
    G.Adj z (F.vertex i) ↔ z = x := by
  constructor
  · intro hadj
    exact h.2 z hz hadj.symm
  · rintro rfl
    exact h.1.symm

omit [Fintype V] in
/-- Distinct rim labels name distinct vertices. -/
theorem label_ne {i j : Fin 5} (h : i≠j) : F.vertex i≠F.vertex j :=
  fun he => h (F.vertex.injective he)

omit [Fintype V] in
/-- Pentagon adjacency transfers to the graph. -/
theorem edge {i j : Fin 5} (h : (SimpleGraph.cycleGraph 5).Adj i j) :
    G.Adj (F.vertex i) (F.vertex j) := (F.adj_iff i j).2 h

omit [Fintype V] in
/-- Pentagon nonadjacency transfers to the graph. -/
theorem nonedge {i j : Fin 5} (h : ¬ (SimpleGraph.cycleGraph 5).Adj i j) :
    ¬ G.Adj (F.vertex i) (F.vertex j) := fun he => h ((F.adj_iff i j).1 he)

omit [Fintype V] in
/-- With private outer labels, the path-contact rule prevents
labels 1 and 3 from both contacting the interior. The other
endpoint is also forbidden by square exclusion, so one of
these two labels is private to its adjacent endpoint. -/
theorem four_path_private_choice (hG : EvenHoleFree G) {S : Set V}
    (hSE : S⊆antineighborhood G ({a} : Set V))
    {x y : V} (P : InducedPath G x y) (hP : P.support=S)
    (h0 : F.PrivateAt S 0 x) (h4 : F.PrivateAt S 4 y)
    (h1 : HasContact G (F.vertex 1) S)
    (h3 : HasContact G (F.vertex 3) S) :
    F.PrivateAt S 1 x ∨ F.PrivateAt S 3 y := by
  have hIS : P.interior⊆S := by
    intro z hz
    obtain ⟨k,_,_,he⟩ := hz
    exact hP ▸ (show z∈P.support from ⟨k,he⟩)
  have hxS : x∈S := hP ▸ (show x∈P.support from ⟨0,P.first⟩)
  have hyS : y∈S := hP ▸ (show y∈P.support from ⟨Fin.last _,P.last⟩)
  have h0I : ¬ HasContact G (F.vertex 0) P.interior := by
    rintro ⟨z,hz,ha⟩
    exact P.interior_ne_left hz (h0.2 z (hIS hz) ha)
  have h4I : ¬ HasContact G (F.vertex 4) P.interior := by
    rintro ⟨z,hz,ha⟩
    exact P.interior_ne_right hz (h4.2 z (hIS hz) ha)
  have h1y : ¬ G.Adj (F.vertex 1) y := by
    intro ha
    exact (show ¬ (SimpleGraph.cycleGraph 5).Adj (1 : Fin 5) 4 by decide)
      (F.residual_contact_clique hG hSE hyS (by decide) ha.symm h4.1.symm)
  have h3x : ¬ G.Adj (F.vertex 3) x := by
    intro ha
    exact (show ¬ (SimpleGraph.cycleGraph 5).Adj (3 : Fin 5) 0 by decide)
      (F.residual_contact_clique hG hSE hxS (by decide) ha.symm h0.1.symm)
  by_cases h1I : HasContact G (F.vertex 1) P.interior
  · right
    have h3I : ¬ HasContact G (F.vertex 3) P.interior := by
      intro h
      exact (F.path_contact_rule hG (hIS.trans hSE) P.interior_cutConnected
        (i := 1) (j := 3) (k := 0) (l := 4)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h1I h).elim h0I h4I
    have huniq (z : V) (hz : z∈S) (ha : G.Adj (F.vertex 3) z) : z=y := by
      rcases P.support_endpoint_or_interior (hP.symm ▸ hz) with he | he | he
      · exact False.elim (h3x (he ▸ ha))
      · exact he
      · exact False.elim (h3I ⟨z,he,ha⟩)
    obtain ⟨z,hz,ha⟩ := h3
    exact ⟨huniq z hz ha ▸ ha,huniq⟩
  · left
    have huniq (z : V) (hz : z∈S) (ha : G.Adj (F.vertex 1) z) : z=x := by
      rcases P.support_endpoint_or_interior (hP.symm ▸ hz) with he | he | he
      · exact he
      · exact False.elim (h1y (he ▸ ha))
      · exact False.elim (h1I ⟨z,he,ha⟩)
    obtain ⟨z,hz,ha⟩ := h1
    exact ⟨huniq z hz ha ▸ ha,huniq⟩

omit [Fintype V] in
/-- The common terminal obstruction: an edge closure and a hub closure
of the same residual path differ in length by one. Labels 0 and 1
are private to its first endpoint, and label 4 to its last. -/
theorem opposite_private_closures (hG : EvenHoleFree G) {S : Set V}
    (hSE : S ⊆ antineighborhood G ({a} : Set V))
    {x y : V} (P : InducedPath G x y) (hxy : x ≠ y) (hP : P.support = S)
    (h0 : F.PrivateAt S 0 x) (h1 : F.PrivateAt S 1 x)
    (h4 : F.PrivateAt S 4 y) : False := by
  have hp : 1 ≤ P.length := by
    by_contra hn
    have he : P.length=0 := by omega
    have h := P.vertexAt_last
    rw [he,P.vertexAt_zero] at h
    exact hxy h
  have hout (i : Fin 5) : F.vertex i ∉ P.support := by
    rw [hP]
    exact F.outside_residual hSE i
  have haout : a ∉ P.support := fun h => (hSE (hP ▸ h)).1 rfl
  have hamiss (z : V) (hz : z ∈ P.support) : ¬ G.Adj z a :=
    fun h => (hSE (hP ▸ hz)).2 a rfl h
  have hEven := path_odd_closure_even hG P hp
    (F.edge (show (SimpleGraph.cycleGraph 5).Adj 0 4 by decide))
    (hout 0) (hout 4)
    (fun z hz => F.privateAt_contact_iff h0 (hP ▸ hz))
    (fun z hz => F.privateAt_contact_iff h4 (hP ▸ hz))
  have hOdd := path_even_closure_odd hG P hp
    (F.adjacent 1).symm (F.adjacent 4)
    (F.label_ne (show (1 : Fin 5) ≠ 4 by decide))
    (F.nonedge (show ¬ (SimpleGraph.cycleGraph 5).Adj 1 4 by decide))
    (hout 1) haout (hout 4)
    (fun z hz => F.privateAt_contact_iff h1 (hP ▸ hz))
    (fun z hz => F.privateAt_contact_iff h4 (hP ▸ hz)) hamiss
  omega

/-- Both four-contact and five-contact normal forms are impossible
by the same opposite-parity closure.

Manuscript statement: `lem:five-wheel`.
-/
theorem no_four_contacts_by_parity (hG : EvenHoleFree G) {E : Set V}
    (hE : E ⊆ antineighborhood G ({a} : Set V))
    (hEC : CutConnected G E) : (F.labels E).card < 4 := by
  by_contra hn
  obtain ⟨S,hSE,hSC,hcard,hmin⟩ := F.exists_minimal_four hEC (by omega)
  have hS := hSE.trans hE
  have hle : (F.labels S).card ≤ 5 := by
    simpa using Finset.card_le_univ (F.labels S)
  by_cases hfive : (F.labels S).card = 5
  · obtain ⟨F',x,y,P,hxy,hP,h0,h1,h4⟩ :=
      F.normalize_five hG hS hSC hmin hfive
    exact F'.opposite_private_closures hG hS P hxy hP h0 h1 h4
  · obtain ⟨F',x,y,P,hxy,hP,h0,h4,_,hothers⟩ :=
      F.normalize_four hG hS hSC hmin (by omega)
    rcases F'.four_path_private_choice hG hS P hP h0 h4
      (hothers 1 (by decide)) (hothers 3 (by decide)) with h1 | h3
    · exact F'.opposite_private_closures hG hS P hxy hP h0 h1 h4
    · let F'' := F'.relabel 4 true
      have h0' : F''.PrivateAt S 0 y := by
        change F'.PrivateAt S (dihedral 4 true 0) y
        rw [show dihedral 4 true 0=4 by decide]
        exact h4
      have h1' : F''.PrivateAt S 1 y := by
        change F'.PrivateAt S (dihedral 4 true 1) y
        rw [show dihedral 4 true 1=3 by decide]
        exact h3
      have h4' : F''.PrivateAt S 4 x := by
        change F'.PrivateAt S (dihedral 4 true 4) x
        rw [show dihedral 4 true 4=0 by decide]
        exact h0
      exact F''.opposite_private_closures hG hS P.reverse hxy.symm
        (P.reverse_support.trans hP) h0' h1' h4'

end FiveWheelFrame

end EvenHoleFreeGraphs
