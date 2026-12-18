module

public import EvenHoleFreeGraphs.Hole.ExteriorJoin
public import EvenHoleFreeGraphs.Hole.MarkerParityOriginal
public import EvenHoleFreeGraphs.Construction.AdjacentMarkers

/-! The two-marker completion of the exterior. All original parity
calculations are delegated to rim-route lemmas. The only case not
reduced to rim-route lemmas is a one-edge endpoint shift. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The exterior graph of a hat rim: the clique join of `G` on the complement of `H`, joining the large class on rim side one with the hat attachments. -/
def HatRim.exteriorGraph {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] : SimpleGraph (Hᶜ : Set V) :=
  cliqueJoinGraph (G.induce Hᶜ) (Subtype.val ⁻¹' R.largeClass 1)
    (Subtype.val ⁻¹' originalY G H) (R.exteriorJoin_data hG D).TZ

/-- False is p, with neighbours Y, X_P and K; true is q,
with neighbours X_Q and K. -/
def HatRim.markerNeighbors {H : Set V} (R : HatRim G H) :
    Bool → Set (Hᶜ : Set V)
  | false => Subtype.val ⁻¹' (originalY G H ∪ R.leafClass 0 ∪ originalK G H)
  | true => Subtype.val ⁻¹' (R.leafClass 1 ∪ originalK G H)

/-- Every exterior vertex is in the antineighbourhood of `H`, a hat attachment, one of the two leaf classes, or a large attachment. -/
theorem HatRim.exterior_cases {H : Set V} (R : HatRim G H)
    (c : AttachmentGeometry G H) (x : (Hᶜ : Set V)) :
    (x:V) ∈ antineighborhood G H ∨ (x:V) ∈ originalY G H ∨
      (x:V) ∈ R.leafClass 0 ∨ (x:V) ∈ R.leafClass 1 ∨ (x:V) ∈ originalK G H := by
  rcases exterior_mem_residual_or_attachment x.property with hm|ha
  · exact Or.inl hm
  · rcases c.classification ha with (hx|hy)|hk
    · rw [← R.leafClass_union] at hx
      exact Or.inr (Or.inr (hx.elim Or.inl (fun h => Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hk)))

/- Every original path lifted from the exterior retains its
interior membership certificate. (Orphaned: no declaration followed.) -/
/-- The first marker row reduced to original paths. The nonedges
of the completed exterior rule out K--K and Y--K⁻ endpoint pairs. -/
theorem HatRim.first_marker_original_odd {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (c : AttachmentGeometry G H) {x y : V}
    (hx : x ∈ originalY G H ∪ R.leafClass 0 ∪ originalK G H)
    (hy : y ∈ originalY G H ∪ R.leafClass 0 ∪ originalK G H)
    (P : InducedPath G x y) (hp : 2 ≤ P.length)
    (hP : P.interior ⊆ antineighborhood G H ∪ R.leafClass 1)
    (hnew₁ : ¬ (x ∈ R.largeClass 1 ∧ y ∈ originalY G H))
    (hnew₂ : ¬ (y ∈ R.largeClass 1 ∧ x ∈ originalY G H)) :
    P.length%2=1 := by
  have hno := P.endpoints_nonadjacent_of_two_le hp
  have hne := P.endpoints_ne_of_pos (by omega)
  have hleaf (a b : V) (ha : a ∈ R.leafClass 0)
      (hb : b ∈ R.leafClass 0 ∪ originalK G H)
      (Q : InducedPath G a b) (hQ : 1 ≤ Q.length)
      (hQI : Q.interior ⊆ antineighborhood G H ∪ R.leafClass 1) :
      Q.length%2=1 :=
    R.leaf_common_closure_odd hG c (by decide : 0≠1) ha hb Q hQ
      (fun z hz => (hQI hz).elim (fun h => Or.inl (Or.inl h)) Or.inr)
  have hhatleaf (a b : V) (ha : a ∈ originalY G H) (hb : b ∈ R.leafClass 0)
      (Q : InducedPath G a b) (hno : ¬ G.Adj a b)
      (hQI : Q.interior ⊆ antineighborhood G H ∪ R.leafClass 1) :
      Q.length%2=1 := by
    have h := R.hat_leaf_exterior_parity hG c ha hb hno Q hQI
    omega
  have hlargehat (a b : V) (ha : a ∈ originalK G H)
      (hb : b ∈ originalY G H) (hnot : ¬ a ∈ R.largeClass 1)
      (Q : InducedPath G a b) (hno : ¬ G.Adj a b)
      (hQI : Q.interior ⊆ antineighborhood G H ∪ R.leafClass 1) :
      Q.length%2=1 := by
    have ha' : a ∈ R.largeClass 0 := by
      have hh := ha
      rw [← R.largeClass_union hG c] at hh
      exact hh.resolve_right hnot
    have h := R.exterior_large_hat_parity hG ha' hb hno Q
      (fun z hz => (hQI hz).elim Or.inl (fun h => Or.inr (R.leafClass_subset_X 1 h)))
    omega
  obtain ⟨Q,hQL,hQI⟩ := P.exists_reverse_with_interior
  have hQr : Q.interior ⊆ antineighborhood G H ∪ R.leafClass 1 := hQI.trans hP
  have hQno : ¬ G.Adj y x := fun h => hno h.symm
  rcases hx with (hx|hx)|hx <;> rcases hy with (hy|hy)|hy
  · exact R.exterior_hats_odd hG c hx hy hne hno P
      (fun z hz => (hP hz).elim Or.inl (fun h => Or.inr (R.leafClass_subset_X 1 h)))
  · exact hhatleaf x y hx hy P hno hP
  · have h := hlargehat y x hy hx (fun ht => hnew₂ ⟨ht,hx⟩) Q hQno hQr
    omega
  · have h := hhatleaf y x hy hx Q hQno hQr
    omega
  · exact hleaf x y hx (Or.inl hy) P (by omega) hP
  · exact hleaf x y hx (Or.inr hy) P (by omega) hP
  · exact hlargehat x y hx hy (fun ht => hnew₁ ⟨ht,hy⟩) P hno hP
  · have h := hleaf y x hy (Or.inr hx) Q (by omega) hQr
    omega
  · exact False.elim (hno (c.large_clique hx hy hne))

/-- The single-p marker test. Its interior misses Y and K and
therefore no join edge is used. -/
theorem HatRim.marker_first_odd {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {x y : (Hᶜ : Set V)}
    (hx : x ∈ R.markerNeighbors false) (hy : y ∈ R.markerNeighbors false)
    (P : InducedPath (R.exteriorGraph hG D) x y) (hp : 2 ≤ P.length)
    (hP : P.interior ⊆ (R.markerNeighbors false)ᶜ) :
    P.length%2=1 := by
  have hI (z : (Hᶜ : Set V)) (hz : z ∈ P.interior) :
      (z:V) ∈ antineighborhood G H ∨ (z:V) ∈ R.leafClass 1 := by
    have hn := hP hz
    rcases R.exterior_cases D.claims z with hm|hy'|hx'|hx'|hk
    · exact Or.inl hm
    · exact False.elim (hn (Or.inl (Or.inl hy')))
    · exact False.elim (hn (Or.inl (Or.inr hx')))
    · exact Or.inr hx'
    · exact False.elim (hn (Or.inr hk))
  have hno := P.endpoints_nonadjacent_of_two_le hp
  obtain ⟨Q,hQL,hQI⟩ := cliqueJoin_path_original
    (R.exteriorJoin_data hG D).TZ P hp (by
      intro z hz
      have hn := hP hz
      exact ⟨fun ht => hn (Or.inr ht.1),fun ht => hn (Or.inl (Or.inl ht))⟩)
  have h := R.first_marker_original_odd hG D.claims hx hy Q.liftInduced
    (by change 2 ≤ Q.length; omega)
    (Q.liftInduced_subset (by rw [hQI]; intro z hz; exact hI z hz))
    (fun h => hno (Or.inr (Or.inl h)))
    (fun h => hno (Or.inr (Or.inr ⟨h.2,h.1⟩)))
  change Q.length%2=1 at h
  omega

/-- The second marker row when the final endpoint is an X_Q leaf.
Either the entire path is original, or removing one edge from
a K⁻ endpoint produces a hat-to-X_Q path of even length. -/
theorem HatRim.marker_second_oriented_odd {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {x y : (Hᶜ : Set V)}
    (hx : x ∈ R.markerNeighbors true) (hy : (y:V) ∈ R.leafClass 1)
    (P : InducedPath (R.exteriorGraph hG D) x y) (hp : 2 ≤ P.length)
    (hP : P.interior ⊆ (R.markerNeighbors true)ᶜ) :
    P.length%2=1 := by
  have hI (z : (Hᶜ : Set V)) (hz : z ∈ P.interior) :
      (z:V) ∈ antineighborhood G H ∪ originalY G H ∪ R.leafClass 0 := by
    have hn := hP hz
    rcases R.exterior_cases D.claims z with hm|hy'|hx'|hx'|hk
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr hy')
    · exact Or.inr hx'
    · exact False.elim (hn (Or.inl hx'))
    · exact False.elim (hn (Or.inr hk))
  have hyT : y ∉ (Subtype.val ⁻¹' R.largeClass 1 : Set (Hᶜ : Set V)) :=
    fun h => originalX_not_K (R.leafClass_subset_X 1 hy) h.1
  rcases cliqueJoin_path_original_or_shift (R.exteriorJoin_data hG D).TZ P hp
    hyT (fun z hz ht => hP hz (Or.inr ht.1)) with h|h
  · obtain ⟨Q,hQL,hQI⟩ := h
    obtain ⟨W,hWL,hWI⟩ := Q.exists_reverse_with_interior
    have h := R.leaf_common_closure_odd hG D.claims (by decide : 1≠0)
      hy hx W.liftInduced (by change 1 ≤ W.length; omega)
      (W.liftInduced_subset (by
        intro z hz
        have h := hWI hz
        rw [hQI] at h
        exact hI z h))
    change W.length%2=1 at h
    omega
  · obtain ⟨z,hz,Q,hQL,hQI⟩ := h
    have hno : ¬ G.Adj (z:V) (y:V) := fun h =>
      R.odd_leaf_anticomplete hG D.claims _ hy _ (Or.inl hz) h.symm
    have h := R.hat_leaf_exterior_parity hG D.claims hz hy hno Q.liftInduced
      (Q.liftInduced_subset (by
        intro t ht
        have hd := hQI ht
        rcases hI t hd.1 with (hm|hy')|hx'
        · exact Or.inl hm
        · exact False.elim (hd.2 hy')
        · exact Or.inr hx'))
    change Q.length%2≠1 at h
    omega

/-- An odd-length exterior induced path of length at least two joins two `true`-marker neighbours, with interior outside the `true`-marker neighbourhood. -/
theorem HatRim.marker_second_odd {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {x y : (Hᶜ : Set V)}
    (hx : x ∈ R.markerNeighbors true) (hy : y ∈ R.markerNeighbors true)
    (P : InducedPath (R.exteriorGraph hG D) x y) (hp : 2 ≤ P.length)
    (hP : P.interior ⊆ (R.markerNeighbors true)ᶜ) :
    P.length%2=1 := by
  rcases hy with hy|hy
  · exact R.marker_second_oriented_odd hG D hx hy P hp hP
  · rcases hx with hx|hx
    · obtain ⟨Q,hQL,hQI⟩ := P.exists_reverse_with_interior
      have h := R.marker_second_oriented_odd hG D (Or.inr hy) hx Q
        (by omega) (hQI.trans hP)
      omega
    · have hne := P.endpoints_ne_of_pos (by omega)
      exact False.elim (P.endpoints_nonadjacent_of_two_le hp
        (Or.inl (D.claims.large_clique hx hy (fun he => hne (Subtype.ext he)))))

/-- The double-marker exterior lies entirely in M. Its endpoints
are a hat or an X_P leaf, and an X_Q leaf. -/
theorem HatRim.marker_double_even {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] {x y : (Hᶜ : Set V)}
    (hx : x ∈ R.markerNeighbors false \ R.markerNeighbors true)
    (hy : y ∈ R.markerNeighbors true \ R.markerNeighbors false)
    (P : InducedPath (R.exteriorGraph hG D) x y)
    (hP : P.interior ⊆ (R.markerNeighbors false ∪ R.markerNeighbors true)ᶜ) :
    P.length%2=0 := by
  have hyQ : (y:V) ∈ R.leafClass 1 := by
    rcases hy.1 with h|h
    · exact h
    · exact False.elim (hy.2 (Or.inr h))
  have hxP : (x:V) ∈ originalY G H ∪ R.leafClass 0 := by
    rcases hx.1 with h|h
    · exact h
    · exact False.elim (hx.2 (Or.inr h))
  have hne : x≠y := fun he => hx.2 (he.symm ▸ hy.1)
  have hn : ¬ (R.exteriorGraph hG D).Adj x y := by
    rintro (h|h|h)
    · exact R.odd_leaf_anticomplete hG D.claims _ hyQ _ hxP h.symm
    · exact hy.2 (Or.inl (Or.inl h.2))
    · exact hy.2 (Or.inr h.2.1)
  have hp := P.two_le_length hne hn
  have hI (z : (Hᶜ : Set V)) (hz : z ∈ P.interior) :
      (z:V) ∈ antineighborhood G H := by
    have hm := hP hz
    rcases R.exterior_cases D.claims z with h|h|h|h|h
    · exact h
    · exact False.elim (hm (Or.inl (Or.inl (Or.inl h))))
    · exact False.elim (hm (Or.inl (Or.inl (Or.inr h))))
    · exact False.elim (hm (Or.inr (Or.inl h)))
    · exact False.elim (hm (Or.inl (Or.inr h)))
  obtain ⟨Q,hQL,hQI⟩ := cliqueJoin_path_original (R.exteriorJoin_data hG D).TZ P hp
    (by
      intro z hz
      have h := hP hz
      exact ⟨fun ht => h (Or.inl (Or.inr ht.1)),
        fun ht => h (Or.inl (Or.inl (Or.inl ht)))⟩)
  have hQM : Q.liftInduced.interior ⊆ antineighborhood G H :=
    Q.liftInduced_subset (by rw [hQI]; intro z hz; exact hI z hz)
  have h : Q.length%2=0 := by
    rcases hxP with hy'|hx'
    · exact R.hat_odd_leaf_connector_even hG D.claims hy' hyQ Q.liftInduced
        (by change 1 ≤ Q.length; omega) hQM
    · exact R.opposite_leaf_connector_even hG D.claims hx' hyQ Q.liftInduced
        (by change 1 ≤ Q.length; omega) hQM
  omega

/-- Manuscript proof: `lem:completed-hole`.
-/
theorem HatRim.markerParity {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] :
    TwoMarkerParity (R.exteriorGraph hG D) R.markerNeighbors := by
  refine ⟨?_,?_⟩
  · intro b x hx y hy _ P hp hP
    cases b
    · exact R.marker_first_odd hG D hx hy P hp hP
    · exact R.marker_second_odd hG D hx hy P hp hP
  · exact fun x hx y hy P hP => R.marker_double_even hG D hx hy P hP

/-- The completed graph: the two-marker graph built on the exterior graph. -/
def HatRim.completedGraph {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] : SimpleGraph ((Hᶜ : Set V) ⊕ Bool) :=
  twoMarkerGraph (R.exteriorGraph hG D) R.markerNeighbors

/-- The full completed graph is EHF, from the genuine counterexample
hypotheses and the two graph-construction tests.

Manuscript statement: `lem:completed-hole`.
-/
theorem HatRim.completedGraph_evenHoleFree {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] :
    EvenHoleFree (R.completedGraph hG D) :=
  twoMarker_evenHoleFree (R.exteriorJoin_evenHoleFree hG D) (R.markerParity hG D)

/-- Edges between original vertices outside the two join classes
are unchanged in the completed graph. -/
theorem HatRim.completed_plain_adj {H : Set V} (R : HatRim G H)
    (hG : EvenHoleFree G) (D : HoleCounterexampleData G H)
    [Fintype (Hᶜ : Set V)] (x z : (Hᶜ : Set V))
    (hxY : (x:V) ∉ originalY G H) (hxK : (x:V) ∉ R.largeClass 1) :
    (R.completedGraph hG D).Adj (Sum.inl x) (Sum.inl z) ↔ G.Adj (x:V) (z:V) := by
  constructor
  · rintro (h|h|h)
    · exact h
    · exact False.elim (hxK h.1)
    · exact False.elim (hxY h.1)
  · exact Or.inl

end EvenHoleFreeGraphs
