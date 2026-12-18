module

public import EvenHoleFreeGraphs.Edge.NeutralBoundary
public import EvenHoleFreeGraphs.Connectors.TwoSidedBoundary

/-! The three separator properties. The two-sided
boundary is a clique, the one-sided boundaries are anticomplete,
and every two-sided boundary vertex sees all of S_c. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Boundary vertices with contacts in both components `E` and `F`. -/
def separatorTwoSided (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Set V :=
  {u | u ∈ separatorBoundary G x y c m ∧ HasContact G u E ∧ HasContact G u F}

/-- Boundary vertices with a contact in `E` and none in `F`. -/
def separatorOneSided (G : SimpleGraph V) (x y c m : V) (E F : Set V) : Set V :=
  {u | u ∈ separatorBoundary G x y c m ∧ HasContact G u E ∧ ¬ HasContact G u F}

omit [Fintype V] in
/-- Boundary vertices of the separator lie in neither component. -/
theorem SeparatorSplit.boundary_outside {x y c m u : V} {E F : Set V}
    (B : SeparatorSplit G x y c m E F) (hu : u ∈ separatorBoundary G x y c m) :
    u ∉ E ∧ u ∉ F :=
  ⟨fun h => (B.left.subset h).2 (Or.inr hu.1.1),
   fun h => (B.right.subset h).2 (Or.inr hu.1.1)⟩

/-- Manuscript proof: `lem:neutral-cut`.
-/
theorem SeparatorSplit.two_sided_clique {x y c m : V} {E F : Set V}
    (B : SeparatorSplit G x y c m E F) (hG : EvenHoleFree G) :
    G.IsClique (separatorTwoSided G x y c m E F) := by
  have h := two_sided_boundary_clique (m:=m) hG B.left.connected B.right.connected
    B.separated
    (fun hm => (B.left.subset hm).2 (Or.inl rfl))
    (fun hm => (B.right.subset hm).2 (Or.inl rfl))
    (fun z hz had => (B.left.subset hz).2 (Or.inr had))
    (fun z hz had => (B.right.subset hz).2 (Or.inr had))
  exact fun u hu v hv hne => h ⟨hu.1.1.1,hu.2⟩ ⟨hv.1.1.1,hv.2⟩ hne

omit [Fintype V] in
/-- A connected terminal region avoiding the support of c contains
a clean exclusive connector. This selects the connectors used in the one-sided and two-sided
boundary arguments. -/
theorem SeparatorPivot.clean_connector_in_region {x y c m : V} {W : Set V}
    (P : SeparatorPivot G x y c m) (hW : CutConnected G W)
    (hWH : W ⊆ edgeJoinOld G x y)
    (hWS : Disjoint W (supportIn G (edgeResidual G x y) c))
    (ha : (W ∩ edgeLeft G x y).Nonempty)
    (hb : (W ∩ edgeLeft G y x).Nonempty) :
    ∃ a b, ∃ Q : InducedPath G a b,
      CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G Q ∧
      Q.interior ⊆ W := by
  obtain ⟨a,ha,b,hb,Q,hQI⟩ := connected_region_connector hW
    (edge_exclusive_disjoint (G:=G) x y) ha hb
  refine ⟨a,b,Q,⟨ha,hb,P.maximal.1.1,
    fun h => P.maximal.1.2.1 ⟨a,ha,h⟩,
    fun h => P.maximal.1.2.2 ⟨b,hb,h⟩,?_⟩,
    fun _ hz => (hQI hz).1⟩
  intro z hz
  have h := hQI hz
  exact ⟨(hWH h.1).resolve_right h.2,
    fun hs => Set.disjoint_left.mp hWS h.1 hs⟩

/-- Select a clean exclusive connector across the two terminal components,
using only a specified set of boundary vertices. On the connector,
the contacts of the pivot are exactly the vertices in that set. -/
theorem SeparatorPivot.clean_connector_across_boundary {x y c m : V} {E F U : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (B : SeparatorSplit G x y c m E F)
    (hU : U ⊆ separatorBoundary G x y c m)
    (hW : CutConnected G ((E ∪ F) ∪ U)) :
    ∃ a b, ∃ Q : InducedPath G a b,
      CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G Q ∧
      Q.support ⊆ (E ∪ F) ∪ U ∧
      ∀ z ∈ Q.support, G.Adj m z ↔ z ∈ U := by
  have hWH : (E ∪ F) ∪ U ⊆ edgeJoinOld G x y := by
    rintro z ((hz|hz)|hz)
    · exact (B.left.subset hz).1
    · exact (B.right.subset hz).1
    · exact Or.inl (hU hz).1.2
  have hWS : Disjoint ((E ∪ F) ∪ U) (supportIn G (edgeResidual G x y) c) := by
    apply Set.disjoint_left.mpr
    rintro z ((hz|hz)|hz) hs
    · exact P.outside_misses_common D hG hsmall hHole hbad (B.left.subset hz) hs.1.symm
    · exact P.outside_misses_common D hG hsmall hHole hbad (B.right.subset hz) hs.1.symm
    · exact (hU hz).2 hs
  obtain ⟨a₀,ha₀⟩ := D.leftNonempty
  obtain ⟨b₀,hb₀⟩ := D.rightNonempty
  obtain ⟨a,b,Q,C,hQI⟩ := P.clean_connector_in_region hW hWH hWS
    ⟨a₀,Or.inl (Or.inl (B.leftTerminal ha₀)),ha₀⟩
    ⟨b₀,Or.inl (Or.inr (B.rightTerminal hb₀)),hb₀⟩
  have hQS : Q.support ⊆ (E ∪ F) ∪ U := by
    intro z hz
    rcases Q.support_endpoint_or_interior hz with he|he|he
    · exact Or.inl (Or.inl (he.symm ▸ B.leftTerminal C.left))
    · exact Or.inl (Or.inr (he.symm ▸ B.rightTerminal C.right))
    · exact hQI he
  refine ⟨a,b,Q,C,hQS,?_⟩
  intro z hz
  constructor
  · intro h
    rcases hQS hz with (he|he)|he
    · exact False.elim ((B.left.subset he).2 (Or.inr h))
    · exact False.elim ((B.right.subset he).2 (Or.inr h))
    · exact he
  · intro he
    exact (hU he).1.1

/-- A cross-edge between the one-sided boundaries would give a clean
exclusive connector with exactly two consecutive pivot contacts.
The odd extreme indices prohibit this, without terminal-path splicing.

Manuscript proof: `lem:neutral-cut`.
-/
theorem SeparatorPivot.one_sided_anticomplete {x y c m : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (B : SeparatorSplit G x y c m E F) :
    Anticomplete G (separatorOneSided G x y c m E F) (separatorOneSided G x y c m F E) := by
  classical
  intro u hu v hv huv
  have hW : CutConnected G ((E ∪ F) ∪ ({u,v} : Set V)) := by
    have he : (E ∪ F) ∪ ({u,v} : Set V) = insert u E ∪ insert v F := by
      ext z
      change ((z∈E ∨ z∈F) ∨ z=u ∨ z=v) ↔ ((z=u ∨ z∈E) ∨ z=v ∨ z∈F)
      tauto
    rw [he]
    exact (B.left.connected.insert_contact hu.2.1).union_contact
      (B.right.connected.insert_contact hv.2.1) (Or.inl rfl) (Or.inl rfl) huv
  have hU : ({u,v} : Set V) ⊆ separatorBoundary G x y c m := by
    rintro z (rfl|rfl)
    · exact hu.1
    · exact hv.1
  obtain ⟨a,b,Q,C,hQS,hm⟩ :=
    P.clean_connector_across_boundary D hG hsmall hHole hbad B hU hW
  obtain ⟨i,j,hi0,hij,hjL,hiOdd,hjOdd,hiC,hjC,hbounds⟩ :=
    C.contact_extremes hG hHole D.edge hbad P.support
  -- The only possible contacts are u and v, which are adjacent.
  -- Distinct extreme vertices would therefore have consecutive indices.
  have hext : i = j := by
    have hiU := (hm _ (Q.vertexAt_mem_support i)).1 hiC
    have hjU := (hm _ (Q.vertexAt_mem_support j)).1 hjC
    rcases hiU with hiU|hiU <;> rcases hjU with hjU|hjU
    · exact Q.vertexAt_inj (by omega) (by omega) (hiU.trans hjU.symm)
    · have had := (Q.vertexAt_adj_iff (i:=i) (j:=j) (by omega) (by omega)).1
          (show G.Adj (Q.vertexAt i) (Q.vertexAt j) by rw [hiU,hjU]; exact huv)
      omega
    · have had := (Q.vertexAt_adj_iff (i:=i) (j:=j) (by omega) (by omega)).1
          (show G.Adj (Q.vertexAt i) (Q.vertexAt j) by rw [hiU,hjU]; exact huv.symm)
      omega
    · exact Q.vertexAt_inj (by omega) (by omega) (hiU.trans hjU.symm)
  have hsingle (z : V) (hz : z ∈ Q.support) (hmz : G.Adj m z) :
      z = Q.vertexAt i := by
    obtain ⟨k,hk,he⟩ := Q.mem_support_iff_index.mp hz
    have h := hbounds k hk (he.symm ▸ hmz)
    have hk' : k=i := by omega
    exact he.symm.trans (congrArg Q.vertexAt hk')
  -- Connectivity forces a crossing of insert u E. Its only possible
  -- cross-edge is uv, but both ends cannot be the unique pivot contact.
  have ha0 : a ∈ Q.support := by
    have h0 := Q.vertexAt_mem_support 0
    rwa [Q.vertexAt_zero] at h0
  have hsub := Q.support_connected (insert u E)
    ⟨a,ha0,Or.inr (B.leftTerminal C.left)⟩ (by
      intro s hs t ht hst
      rcases hQS ht with (htE|htF)|htU
      · exact Or.inr htE
      · rcases hs.2 with hsu|hsE
        · exact False.elim (hu.2.2 ⟨t,htF,by rw [← hsu]; exact hst⟩)
        · exact False.elim (B.separated.2 s hsE t htF hst)
      · rcases htU with htu|htv
        · exact Or.inl htu
        · rcases hs.2 with hsu|hsE
          · have hus : u ∈ Q.support := by rw [← hsu]; exact hs.1
            have hvt : v ∈ Q.support := by rw [← htv]; exact ht
            exact False.elim (huv.ne ((hsingle u hus hu.1.1.1).trans
              (hsingle v hvt hv.1.1.1).symm))
          · have hvs : G.Adj v s := by rw [← htv]; exact hst.symm
            exact False.elim (hv.2.2 ⟨s,hsE,hvs⟩))
  have hbL := hsub (Q.vertexAt_last ▸ Q.vertexAt_mem_support Q.length)
  rcases hbL with he|hbE
  · exact (B.boundary_outside hu.1).2 (he ▸ B.rightTerminal C.right)
  · exact Set.disjoint_left.mp B.separated.1 hbE (B.rightTerminal C.right)

/-- A two-sided boundary vertex gives the singleton case of the
same clean-connector construction. -/
theorem SeparatorPivot.two_sided_clean_connector {x y c m u : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (B : SeparatorSplit G x y c m E F)
    (hu : u ∈ separatorTwoSided G x y c m E F) :
    ∃ a b, ∃ Q : InducedPath G a b,
      CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G Q ∧
      ∀ z ∈ Q.support, G.Adj m z ↔ z=u := by
  obtain ⟨q,hq,huq⟩ := hu.2.2
  have hW : CutConnected G ((E ∪ F) ∪ ({u} : Set V)) := by
    have he : (E ∪ F) ∪ ({u} : Set V) = insert u E ∪ F := by
      ext z
      change ((z∈E ∨ z∈F) ∨ z=u) ↔ ((z=u ∨ z∈E) ∨ z∈F)
      tauto
    rw [he]
    exact (B.left.connected.insert_contact hu.2.1).union_contact B.right.connected
      (show u ∈ insert u E from Or.inl rfl) hq huq
  have hU : ({u} : Set V) ⊆ separatorBoundary G x y c m := by
    rintro z rfl
    exact hu.1
  obtain ⟨a,b,Q,C,_,hm⟩ :=
    P.clean_connector_across_boundary D hG hsmall hHole hbad B hU hW
  exact ⟨a,b,Q,C,hm⟩

/-- The unique contact of m is shared by every common-support
vertex, by the general odd-bridge intersection theorem.

Manuscript proof: `lem:neutral-cut`.
-/
theorem SeparatorPivot.two_sided_complete_support {x y c m : V} {E F : Set V}
    (P : SeparatorPivot G x y c m) (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (B : SeparatorSplit G x y c m E F) :
    ∀ u ∈ separatorTwoSided G x y c m E F,
      ∀ s ∈ supportIn G (edgeResidual G x y) c, G.Adj u s := by
  intro u hu s hs
  obtain ⟨a,b,Q,C,hm⟩ := P.two_sided_clean_connector D hG hsmall hHole hbad B hu
  obtain ⟨z,hz,hmz,hsz⟩ := C.shared_contact hG hHole D.edge hbad P.support hs
  have he := (hm z hz).1 hmz
  exact he ▸ hsz.symm

end EvenHoleFreeGraphs
