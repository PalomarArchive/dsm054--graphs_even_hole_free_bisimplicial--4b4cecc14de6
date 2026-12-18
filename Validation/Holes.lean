module

public import Validation.Fixtures

/-! Hole witnesses use explicit cyclic orderings. Negative cases use
an independent necessary condition: an induced cycle is two-regular
on its vertex set. We do not equate two-regularity with being a hole. -/

@[expose] public section

namespace EvenHoleFreeGraphs.Validation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` is two-regular in `G`: every vertex of `S` has exactly two neighbours in `S`. -/
def TwoRegular (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S → (S.filter (G.Adj v)).card = 2

/-- Decidability of `TwoRegular`, by unfolding the definition. -/
instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (TwoRegular G S) := by
  unfold TwoRegular
  infer_instance

omit [Fintype V] [DecidableEq V] in
/-- A hole of length `n` gives a finite set of size `n` that is two-regular. -/
theorem hole_finset_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} {H : Set V} (h : IsHoleOfLength G n H) :
    ∃ S : Finset V, (S : Set V) = H ∧ S.card = n ∧ TwoRegular G S := by
  obtain ⟨hn,f,hH,had⟩ := h
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+3 := ⟨n-3,by omega⟩
  let S : Finset V := Finset.univ.map f
  refine ⟨S,?_,by simp [S],?_⟩
  · rw [← hH]
    ext v
    change v ∈ Finset.univ.map f ↔ v ∈ Set.range f
    simp
  · intro v hv
    change v ∈ Finset.univ.map f at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    have hmap :
        S.filter (G.Adj (f i)) =
          (Finset.univ.filter ((SimpleGraph.cycleGraph (k+3)).Adj i)).map f := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwS,hwAdj⟩ := Finset.mem_filter.mp hw
        change w ∈ Finset.univ.map f at hwS
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hwS
        exact Finset.mem_map.mpr
          ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(had i j).mp hwAdj⟩,rfl⟩
      · intro hw
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hw
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩,
            (had i j).mpr (Finset.mem_filter.mp hj).2⟩
    have hfilter :
        Finset.univ.filter ((SimpleGraph.cycleGraph (k+3)).Adj i) =
          (SimpleGraph.cycleGraph (k+3)).neighborFinset i := by
      ext j
      simp [SimpleGraph.mem_neighborFinset]
    rw [hmap,Finset.card_map,hfilter]
    exact SimpleGraph.cycleGraph_degree_three_le (v := i)

omit [Fintype V] [DecidableEq V] in
/-- Independent finite certificate sufficient to exclude all even holes. -/
theorem evenHoleFree_of_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ S : Finset V, 4 ≤ S.card → S.card % 2 = 0 → ¬ TwoRegular G S) :
    EvenHoleFree G := by
  intro k hk H hh
  obtain ⟨S,_,hs,hr⟩ := hole_finset_certificate G hh
  exact h S (by omega) (by omega) hr

omit [Fintype V] [DecidableEq V] in
/-- No hole exists when every two-regular set of size at least four is excluded. -/
theorem no_hole_of_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ S : Finset V, 4 ≤ S.card → ¬ TwoRegular G S) :
    ∀ H : Set V, ¬ IsHole G H := by
  rintro H ⟨n,hn⟩
  obtain ⟨S,_,hs,hr⟩ := hole_finset_certificate G hn
  exact h S (by rw [hs]; exact hn.1) hr

omit [DecidableEq V] in
/-- A hole has length at most the number of vertices. -/
theorem hole_length_le_order (G : SimpleGraph V) {n : ℕ} {H : Set V}
    (h : IsHoleOfLength G n H) : n ≤ Fintype.card V := by
  obtain ⟨_,f,_,_⟩ := h
  simpa using Fintype.card_le_of_embedding f

omit [Fintype V] [DecidableEq V] in
/-- A cyclic ordering of a finite set with the right adjacency gives a hole on that set. -/
theorem hole_of_ordering (G : SimpleGraph V) (n : ℕ) (S : Finset V)
    (f : Fin n → V) (hn : 4 ≤ n)
    (hinj : ∀ i j, f i = f j → i = j)
    (hrange : ∀ v : V, (∃ i, f i = v) ↔ v ∈ S)
    (had : ∀ i j, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j) :
    IsHoleOfLength G n (S : Set V) := by
  refine ⟨hn,⟨f,fun _ _ h => hinj _ _ h⟩,?_,had⟩
  ext v
  exact hrange v

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- `square` is a hole on all its vertices. -/
theorem square_hole : IsHoleOfLength square 4 Set.univ := by
  simpa using hole_of_ordering square 4 Finset.univ id
    (by decide) (by decide) (by decide) (by decide)

/-- `pentagon` is a hole on all its vertices. -/
theorem pentagon_hole : IsHoleOfLength pentagon 5 Set.univ := by
  simpa using hole_of_ordering pentagon 5 Finset.univ id
    (by decide) (by decide) (by decide) (by decide)

/-- `hexagon` is a hole on all its vertices. -/
theorem hexagon_hole : IsHoleOfLength hexagon 6 Set.univ := by
  simpa using hole_of_ordering hexagon 6 Finset.univ id
    (by decide) (by decide) (by decide) (by decide)

/-- `heptagon` is a hole on all its vertices. -/
theorem heptagon_hole : IsHoleOfLength heptagon 7 Set.univ := by
  simpa using hole_of_ordering heptagon 7 Finset.univ id
    (by decide) (by decide) (by decide) (by decide)

-- A nontrivial cyclic reordering must give the same hole.
/-- The same five-cycle is a hole under a nontrivial cyclic reordering of its vertices. -/
theorem pentagon_reordered : IsHoleOfLength pentagon 5 Set.univ := by
  simpa using hole_of_ordering pentagon 5 Finset.univ ![2,1,0,4,3]
    (by decide) (by decide) (by decide) (by decide)

/-- The five-rim of `fiveWheel` is a hole. -/
theorem wheel_rim_hole :
    IsHoleOfLength fiveWheel 5 (↑({0,1,2,3,4} : Finset (Fin 6)) : Set (Fin 6)) := by
  exact hole_of_ordering fiveWheel 5 {0,1,2,3,4} ![0,1,2,3,4]
    (by decide) (by decide) (by decide) (by decide)

/-- The five-cycle of `pentagonTail` is a hole. -/
theorem tail_rim_hole :
    IsHoleOfLength pentagonTail 5 (↑({0,1,2,3,4} : Finset (Fin 7)) : Set (Fin 7)) := by
  exact hole_of_ordering pentagonTail 5 {0,1,2,3,4} ![0,1,2,3,4]
    (by decide) (by decide) (by decide) (by decide)

/-- The Petersen graph has a six-vertex hole. -/
theorem petersen_six_hole :
    IsHoleOfLength petersen 6 (↑({0,1,5,6,7,9} : Finset (Fin 10)) : Set (Fin 10)) := by
  exact hole_of_ordering petersen 6 {0,1,5,6,7,9} ![0,1,6,9,7,5]
    (by decide) (by decide) (by decide) (by decide)

/-- The square component of `squareAndK33` is a hole. -/
theorem squareAndK33_hole :
    IsHoleOfLength squareAndK33 4 (↑({0,1,2,3} : Finset (Fin 10)) : Set (Fin 10)) := by
  exact hole_of_ordering squareAndK33 4 {0,1,2,3} ![0,1,2,3]
    (by decide) (by decide) (by decide) (by decide)

/-- `square` is not even-hole-free. -/
theorem square_not_evenHoleFree : ¬ EvenHoleFree square :=
  fun h => h 2 (by decide) Set.univ square_hole

/-- `hexagon` is not even-hole-free. -/
theorem hexagon_not_evenHoleFree : ¬ EvenHoleFree hexagon :=
  fun h => h 3 (by decide) Set.univ hexagon_hole

/-- The Petersen graph is not even-hole-free. -/
theorem petersen_not_evenHoleFree : ¬ EvenHoleFree petersen :=
  fun h => h 3 (by decide) _ petersen_six_hole

/-- The triangle has no hole on all its vertices. -/
theorem triangle_not_hole : ¬ IsHole triangle Set.univ := by
  rintro ⟨n,h⟩
  have hb := hole_length_le_order triangle h
  have hc : Fintype.card (Fin 3) = 3 := by simp
  have hn := h.1
  omega

/-- `pentagon` has no four-vertex hole. -/
theorem pentagon_wrong_length : ¬ IsHoleOfLength pentagon 4 Set.univ := by
  intro h
  obtain ⟨S,hS,hcard,_⟩ := hole_finset_certificate pentagon h
  have he : S = Finset.univ := by
    ext v
    have hv : v ∈ (S : Set (Fin 5)) := by rw [hS]; trivial
    simp [show v ∈ S from hv]
  rw [he] at hcard
  simp at hcard

/-- `pentagon` has no five-hole on the vertex set `{0,1,2,3}`. -/
theorem pentagon_wrong_vertex_set :
    ¬ IsHoleOfLength pentagon 5 (↑({0,1,2,3} : Finset (Fin 5)) : Set (Fin 5)) := by
  intro h
  obtain ⟨S,hS,hcard,_⟩ := hole_finset_certificate pentagon h
  have he : S = {0,1,2,3} := Finset.coe_injective hS
  rw [he] at hcard
  exact (by decide : ¬ ({0,1,2,3} : Finset (Fin 5)).card = 5) hcard

/-- `emptyGraph` has no holes. -/
theorem emptyGraph_no_holes : ∀ H : Set _, ¬ IsHole emptyGraph H :=
  no_hole_of_certificate emptyGraph (by decide)

/-- `isolated` has no holes. -/
theorem isolated_no_holes : ∀ H : Set _, ¬ IsHole isolated H :=
  no_hole_of_certificate isolated (by decide)

/-- `edgeless4` has no holes. -/
theorem edgeless4_no_holes : ∀ H : Set _, ¬ IsHole edgeless4 H :=
  no_hole_of_certificate edgeless4 (by decide)

/-- `path5` has no holes. -/
theorem path5_no_holes : ∀ H : Set _, ¬ IsHole path5 H :=
  no_hole_of_certificate path5 (by decide)

/-- `claw` has no holes. -/
theorem claw_no_holes : ∀ H : Set _, ¬ IsHole claw H :=
  no_hole_of_certificate claw (by decide)

/-- `triangle` has no holes. -/
theorem triangle_no_holes : ∀ H : Set _, ¬ IsHole triangle H :=
  no_hole_of_certificate triangle (by decide)

/-- `diamond` has no holes. -/
theorem diamond_no_holes : ∀ H : Set _, ¬ IsHole diamond H :=
  no_hole_of_certificate diamond (by decide)

/-- `complete4` has no holes. -/
theorem complete4_no_holes : ∀ H : Set _, ¬ IsHole complete4 H :=
  no_hole_of_certificate complete4 (by decide)

/-- `emptyGraph` is even-hole-free. -/
theorem emptyGraph_evenHoleFree : EvenHoleFree emptyGraph :=
  evenHoleFree_of_certificate emptyGraph (by decide)

/-- `isolated` is even-hole-free. -/
theorem isolated_evenHoleFree : EvenHoleFree isolated :=
  evenHoleFree_of_certificate isolated (by decide)

/-- `edgeless4` is even-hole-free. -/
theorem edgeless4_evenHoleFree : EvenHoleFree edgeless4 :=
  evenHoleFree_of_certificate edgeless4 (by decide)

/-- `path5` is even-hole-free. -/
theorem path5_evenHoleFree : EvenHoleFree path5 :=
  evenHoleFree_of_certificate path5 (by decide)

/-- `claw` is even-hole-free. -/
theorem claw_evenHoleFree : EvenHoleFree claw :=
  evenHoleFree_of_certificate claw (by decide)

/-- `triangle` is even-hole-free. -/
theorem triangle_evenHoleFree : EvenHoleFree triangle :=
  evenHoleFree_of_certificate triangle (by decide)

/-- `diamond` is even-hole-free. -/
theorem diamond_evenHoleFree : EvenHoleFree diamond :=
  evenHoleFree_of_certificate diamond (by decide)

/-- `complete4` is even-hole-free. -/
theorem complete4_evenHoleFree : EvenHoleFree complete4 :=
  evenHoleFree_of_certificate complete4 (by decide)

/-- `pentagon` is even-hole-free. -/
theorem pentagon_evenHoleFree : EvenHoleFree pentagon :=
  evenHoleFree_of_certificate pentagon (by decide)

/-- `heptagon` is even-hole-free. -/
theorem heptagon_evenHoleFree : EvenHoleFree heptagon :=
  evenHoleFree_of_certificate heptagon (by decide)

/-- `fiveWheel` is even-hole-free. -/
theorem fiveWheel_evenHoleFree : EvenHoleFree fiveWheel :=
  evenHoleFree_of_certificate fiveWheel (by decide)

/-- `pentagonTail` is even-hole-free. -/
theorem pentagonTail_evenHoleFree : EvenHoleFree pentagonTail :=
  evenHoleFree_of_certificate pentagonTail (by decide)

/-- `wheelWithIsolate` is even-hole-free. -/
theorem wheelWithIsolate_evenHoleFree : EvenHoleFree wheelWithIsolate :=
  evenHoleFree_of_certificate wheelWithIsolate (by decide)

end EvenHoleFreeGraphs.Validation
