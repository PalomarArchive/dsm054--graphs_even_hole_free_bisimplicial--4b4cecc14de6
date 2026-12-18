module

public import EvenHoleFreeGraphs.Core.NeighborhoodDomination
public import EvenHoleFreeGraphs.Core.Holes
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation

/-! Finite certificate tools for the sharpness examples. These use the
production definitions, never Challenge or Validation. -/

@[expose] public section

namespace EvenHoleFreeGraphs.Boundary

/-- The simple graph on `Fin n` whose edges are the listed pairs, symmetrised. -/
def edgeGraph {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => (a,b) ∈ edges)

instance {n : ℕ} (edges : List (Fin n × Fin n)) :
    DecidableRel (edgeGraph edges).Adj :=
  fun a b => inferInstanceAs
    (Decidable (a ≠ b ∧ ((a,b) ∈ edges ∨ (b,a) ∈ edges)))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` is two-regular in `G`: every vertex of `S` has exactly two neighbours in `S`. -/
def TwoRegular (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S → (S.filter (G.Adj v)).card = 2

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


/-- The antineighbourhood of `S` as a finset: vertices outside `S` with no neighbour in `S`. -/
def anti (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v s)

/-- The finset `anti` agrees with the production set-valued
`antineighborhood`. -/
theorem anti_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (anti G S : Set V) = antineighborhood G (S : Set V) := by
  ext v
  change v ∈ anti G S ↔ v ∉ S ∧ ∀ s : V, s ∈ S → ¬ G.Adj v s
  simp [anti]

/-- If `anti G S` equals `T`, then the antineighbourhood of `S` equals `T`. -/
theorem anti_exact (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (h : anti G S = T) : antineighborhood G (S : Set V) = (T : Set V) := by
  rw [← anti_eq,h]


/-- A finset is a clique when any two distinct members are adjacent. -/
def CliqueTest (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ a b : V, a ∈ C → b ∈ C → a ≠ b → G.Adj a b

instance (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Decidable (CliqueTest G C) := by
  unfold CliqueTest
  infer_instance

omit [Fintype V] [DecidableEq V] in
/-- `CliqueTest` is equivalent to `IsClique` on the underlying set. -/
theorem cliqueTest_iff (G : SimpleGraph V) (C : Finset V) :
    CliqueTest G C ↔ G.IsClique (C : Set V) := by
  constructor
  · intro h a ha b hb hab
    exact h a b ha hb hab
  · intro h a b ha hb hab
    exact h ha hb hab


omit [Fintype V] [DecidableEq V] in
/-- A specified finite partition is a certificate of a two-clique cover. -/
theorem bisimplicial_of_cover (G : SimpleGraph V) (v : V) (C D : Finset V)
    (hC : CliqueTest G C) (hD : CliqueTest G D)
    (h : ∀ w : V, G.Adj v w ↔ w ∈ C ∨ w ∈ D) :
    Bisimplicial G v := by
  refine ⟨(C : Set V),(D : Set V),(cliqueTest_iff G C).mp hC,
    (cliqueTest_iff G D).mp hD,?_⟩
  ext w
  exact h w

instance (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d : V) :
    Decidable (ClawAt G a b c d) := by
  unfold ClawAt
  infer_instance

/-- Exact residual certificates turn a finite list of bad vertices into
failure of the desired conclusion. -/
theorem no_protected_witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q R : Finset V) (hR : anti G Q = R)
    (hbad : ∀ v ∈ R, ¬ Bisimplicial G v) :
    ¬ ∃ v ∈ antineighborhood G (Q : Set V), Bisimplicial G v := by
  rintro ⟨v,hv,hb⟩
  rw [anti_exact G Q R hR] at hv
  exact hbad v hv hb

end EvenHoleFreeGraphs.Boundary
