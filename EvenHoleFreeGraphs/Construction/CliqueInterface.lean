module

public import EvenHoleFreeGraphs.Core.ClosingPathParity
public import EvenHoleFreeGraphs.Core.ConstructionPaths
public import EvenHoleFreeGraphs.Core.Induced

/-! An arbitrary clique interface has only two exterior-path tests.
This abstracts the hole geometry of both marker replacement and
clique completion. The exterior graph is the induced graph outside
the interface; no assumption about how the interface was constructed
is made. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {J : SimpleGraph V}

/-- Exterior paths are expressed in the completed graph, but avoid
the whole interface. The double row includes length-one paths. -/
structure CliqueInterfaceParity (J : SimpleGraph V) (K : Set V) : Prop where
  single : ∀ t ∈ K, ∀ {a b : V} (P : InducedPath J a b),
    P.support ⊆ Kᶜ → 2 ≤ P.length → J.Adj t a → J.Adj t b →
    (∀ v ∈ P.interior, ¬ J.Adj t v) → P.length % 2 = 1
  double : ∀ t ∈ K, ∀ u ∈ K, t ≠ u →
    ∀ {a b : V} (P : InducedPath J a b),
    P.support ⊆ Kᶜ → 1 ≤ P.length →
    (∀ v ∈ P.support, J.Adj v t ↔ v = a) →
    (∀ v ∈ P.support, J.Adj v u ↔ v = b) →
    P.length % 2 = 0

omit [Fintype V] in
/-- A hole meets a clique in at most two consecutive vertices.
After orienting that interface interval, the same exterior arc
supplies either parity test.

Manuscript statement: `lem:clique-interface`.
-/
theorem cliqueInterface_evenHoleFree {K : Set V}
    (hK : J.IsClique K)
    (hE : EvenHoleFree (J.induce Kᶜ))
    (D : CliqueInterfaceParity J K) : EvenHoleFree J := by
  classical
  intro k hk H hH
  obtain ⟨hn,f,_,ha⟩ := hH
  let n := 2*k
  have hn' : 4 ≤ n := hn
  have hnEven : n = 2*k := rfl
  -- In both nonempty interface cases, read the same exterior arc.
  have hcase (g : Fin n ↪ V)
      (hg : ∀ i j, J.Adj (g i) (g j) ↔ (SimpleGraph.cycleGraph n).Adj i j)
      (d : ℕ) (hd : d=1 ∨ d=2)
      (h0 : arcVertex (by omega : 0 < n) g 0 ∈ K)
      (h1 : d=2 → arcVertex (by omega : 0 < n) g 1 ∈ K)
      (hold : ∀ i, d ≤ i → i ≤ n-1 →
        arcVertex (by omega : 0 < n) g i ∉ K) : False := by
    let w := arcVertex (by omega : 0 < n) g
    have hd1 : 1 ≤ d := by omega
    have hd2 : d ≤ 2 := by omega
    have hcyc (i j : ℕ) (hi : i < n) (hj : j < n) :
        J.Adj (w i) (w j) ↔
          i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n) :=
      arcVertex_adj_cycle hn' g hg hi hj
    let P := inducedPath_of_arc hn' g hg (l:=d) (r:=n-1)
      (by omega) (by omega) (by omega)
    have hPL : P.length=n-1-d := rfl
    have hidx (i : ℕ) (hi : i ≤ P.length) :
        P.vertexAt i=w (d+i) :=
      inducedPath_of_arc_vertexAt hn' g hg _ _ _ (by omega)
    have hPS : P.support ⊆ Kᶜ := by
      intro z hz
      obtain ⟨i,hi,he⟩ := P.mem_support_iff_index.mp hz
      rw [hidx i hi] at he
      exact he ▸ hold (d+i) (by omega) (by omega)
    rcases hd with hd|hd
    · have hleft : J.Adj (w 0) (w d) :=
        (hcyc 0 d (by omega) (by omega)).2 (by omega)
      have hright : J.Adj (w 0) (w (n-1)) :=
        (hcyc 0 (n-1) (by omega) (by omega)).2 (by omega)
      have hmiss (z : V) (hz : z ∈ P.interior) : ¬ J.Adj (w 0) z := by
        intro h
        obtain ⟨i,hi,hil,he⟩ := P.exists_interior_offset hz
        rw [hidx i (by omega)] at he
        have hc := (hcyc 0 (d+i) (by omega) (by omega)).1
          (he.symm ▸ h)
        omega
      have hp := D.single (w 0) h0 P hPS (by omega) hleft hright hmiss
      omega
    · have hne : w 1 ≠ w 0 :=
        ((hcyc 1 0 (by omega) (by omega)).2 (by omega)).ne
      have hleft : ∀ z ∈ P.support, J.Adj z (w 1) ↔ z=w d := by
        intro z hz
        constructor
        · intro h
          obtain ⟨i,hi,he⟩ := P.mem_support_iff_index.mp hz
          rw [hidx i hi] at he
          have hc := (hcyc (d+i) 1 (by omega) (by omega)).1 (he.symm ▸ h)
          have hzero : i=0 := by omega
          rw [hzero,Nat.add_zero] at he
          exact he.symm
        · intro he
          exact he.symm ▸ (hcyc d 1 (by omega) (by omega)).2 (by omega)
      have hright : ∀ z ∈ P.support, J.Adj z (w 0) ↔ z=w (n-1) := by
        intro z hz
        constructor
        · intro h
          obtain ⟨i,hi,he⟩ := P.mem_support_iff_index.mp hz
          rw [hidx i hi] at he
          have hc := (hcyc (d+i) 0 (by omega) (by omega)).1 (he.symm ▸ h)
          have heq : d+i=n-1 := by omega
          rw [heq] at he
          exact he.symm
        · intro he
          exact he.symm ▸ (hcyc (n-1) 0 (by omega) (by omega)).2 (by omega)
      have hp := D.double (w 1) (h1 hd) (w 0) h0 hne P hPS (by omega) hleft hright
      omega
  by_cases hex : ∃ i : Fin n, f i ∈ K
  · obtain ⟨i,hi⟩ := hex
    by_cases htwo : ∃ j : Fin n, j≠i ∧ f j∈K
    · obtain ⟨j,hji,hj⟩ := htwo
      have hij := hK hi hj (fun he => hji (f.injective he).symm)
      obtain ⟨g,_,hg,hg0,hg1⟩ := orient_hole_edge_exact hn' f ha i j hij
      let w := arcVertex (by omega : 0 < n) g
      have h0 : w 0=f i := by
        rw [show w 0=g ⟨0,by omega⟩ from arcVertex_fin _ g ⟨0,by omega⟩,hg0]
      have h1 : w 1=f j := by
        rw [show w 1=g ⟨1,by omega⟩ from arcVertex_fin _ g ⟨1,by omega⟩,hg1]
      have hhold (p : ℕ) (hp : 2≤p) (hp' : p≤n-1) : w p∉K := by
        intro hpK
        have hne (q : ℕ) (hq : q≤1) : w q≠w p := by
          intro he
          have he' := arcVertex_inj_on (by omega : 0 < n) g
            (l:=0) (r:=n-1) (by omega) (by omega)
            (Nat.zero_le _) (by omega : q≤n-1) (Nat.zero_le _) hp' he
          omega
        have h0p := (arcVertex_adj_cycle hn' g hg
          (i:=0) (j:=p) (by omega) (by omega)).1
          (hK (by rwa [← h0] at hi) hpK (hne 0 (by omega)))
        have h1p := (arcVertex_adj_cycle hn' g hg
          (i:=1) (j:=p) (by omega) (by omega)).1
          (hK (by rwa [← h1] at hj) hpK (hne 1 (by omega)))
        omega
      exact hcase g hg 2 (Or.inr rfl) (by rwa [← h0] at hi)
        (fun _ => by rwa [← h1] at hj) hhold
    · let g := rotateEmbedding f i
      have hg (s t : Fin n) : J.Adj (g s) (g t) ↔
          (SimpleGraph.cycleGraph n).Adj s t :=
        (ha _ _).trans (rotateIndex_adj hn' i s t)
      let w := arcVertex (by omega : 0 < n) g
      have h0 : w 0=f i := by
        change f (rotateIndex i (arcIndex _ 0))=f i
        have he : arcIndex (by omega : 0 < n) 0=⟨0,by omega⟩ :=
          Fin.ext (by rw [arcIndex_val,ite_eq_left (by omega)])
        rw [he,rotateIndex_zero]
      have hhold (p : ℕ) (hp : 1≤p) (hp' : p≤n-1) : w p∉K := by
        intro hpK
        have hpi : rotateIndex i (arcIndex (by omega : 0 < n) p)=i := by
          by_contra hne
          exact htwo ⟨_,hne,hpK⟩
        have he : w p=w 0 := by
          rw [h0]
          change f (rotateIndex i (arcIndex _ p))=f i
          exact congrArg (fun j => f j) hpi
        have he' := arcVertex_inj_on (by omega : 0 < n) g
          (l:=0) (r:=n-1) (by omega) (by omega)
          (Nat.zero_le _) hp' (Nat.zero_le _) (by omega : 0≤n-1) he
        omega
      exact hcase g hg 1 (Or.inl rfl) (by rwa [← h0] at hi)
        (fun h => by omega) hhold
  · let e : Fin n ↪ (Kᶜ : Set V) :=
      ⟨fun i => ⟨f i,fun hi => hex ⟨i,hi⟩⟩,
        fun _ _ he => f.injective (congrArg Subtype.val he)⟩
    exact hE k hk (Set.range e) ⟨hn,e,rfl,ha⟩

omit [Fintype V] in
/-- The tests are also necessary. A one-vertex interface closure
adds two edges, and a two-vertex closure adds three.

Manuscript statement: `lem:clique-interface`.
-/
theorem EvenHoleFree.cliqueInterfaceParity {K : Set V}
    (hJ : EvenHoleFree J) (hK : J.IsClique K) :
    CliqueInterfaceParity J K := by
  constructor
  · intro t ht a b P hPS hL hta htb hmiss
    exact inducedPath_sector_odd hJ P (by omega) hta.symm htb
      (fun h => hPS (by obtain ⟨i,_,_,he⟩ := h; exact ⟨i,he⟩) ht) hmiss
  · intro t ht u hu hne a b P hPS hL hleft hright
    exact path_odd_closure_even hJ P hL (hK ht hu hne)
      (fun h => hPS h ht) (fun h => hPS h hu) hleft hright

end EvenHoleFreeGraphs
