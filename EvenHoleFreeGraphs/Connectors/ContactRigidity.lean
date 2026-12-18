module

public import EvenHoleFreeGraphs.Core.IndexedConnector
public import EvenHoleFreeGraphs.Core.LocalObstructions

/-! First-contact rigidity, valid for either fixed connector parity. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- All connectors from a family to a reference endpoint have one
parity and dominate the residual. Domination includes both endpoints. -/
def ConnectorRule (G : SimpleGraph V) (A M : Set V) (d : V) (ε : ℕ) : Prop :=
  ∀ a ∈ A, ∀ P : InducedPath G a d, P.interior ⊆ M →
    P.length % 2 = ε ∧ ∀ m ∈ M, m ∈ P.support ∨ HasContact G m P.support

omit [Fintype V] in
/-- The interior contacts of any member of the starting family form
an initial interval of odd length, or are empty.

Manuscript statement: `lem:prefix`.
-/
theorem connector_contacts_prefix (hG : SquareFree G)
    {A M : Set V} {a a' d : V} {ε : ℕ}
    (hrule : ConnectorRule G A M d ε)
    (ha : a ∈ A) (ha' : a' ∈ A) (had : a ≠ d)
    (ha'M : a' ∉ M) (ha'd : a' ≠ d) (hno : ¬ G.Adj a' d)
    (P : InducedPath G a d) (hP : P.interior ⊆ M) :
    ∃ j, j < P.length ∧ (j=0 ∨ j%2=1) ∧
      ∀ i, 0 < i → i < P.length → (G.Adj a' (P.vertexAt i) ↔ i ≤ j) := by
  classical
  have hpos : 0 < P.length := by
    by_contra h
    have he : P.length=0 := by omega
    have hlast : P.vertexAt 0 = d := by rw [← he,P.vertexAt_last]
    exact had (P.vertexAt_zero.symm.trans hlast)
  by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ P.length-1 ∧ G.Adj a' (P.vertexAt i)
  · obtain ⟨j,hj,hjL,hcontact,hlast⟩ := exists_last_index hex
    have hjlt : j < P.length := by omega
    have hout (i : ℕ) (hji : j ≤ i) (hi : i ≤ P.length) :
        a' ≠ P.vertexAt i := by
      intro he
      by_cases hil : i=P.length
      · have hlast : P.vertexAt i = d := by rw [hil,P.vertexAt_last]
        exact ha'd (he.trans hlast)
      · exact ha'M (he.symm ▸ hP (P.vertexAt_interior (by omega) (by omega)))
    have hmiss (i : ℕ) (hji : j < i) (hi : i ≤ P.length) :
        ¬ G.Adj a' (P.vertexAt i) := by
      by_cases hil : i=P.length
      · rw [hil,P.vertexAt_last]; exact hno
      · exact hlast i hji (by omega)
    obtain ⟨Q,hQL,hQidx⟩ := P.attach_last_contact hjlt.le hout hcontact hmiss
    have hQM : Q.interior ⊆ M := by
      intro v hv
      obtain ⟨i,hi,hil,he⟩ := Q.exists_interior_offset hv
      rw [hQidx i hi hil.le] at he
      exact he ▸ hP (P.vertexAt_interior (i := j+i-1) (by omega) (by omega))
    have hparP := (hrule a ha P hP).1
    have hparQ := (hrule a' ha' Q hQM).1
    have hjodd : j%2=1 := by omega
    have hprefix (i : ℕ) (hi : 0 < i) (hij : i+2 ≤ j) :
        G.Adj a' (P.vertexAt i) := by
      have hiM := hP (P.vertexAt_interior hi (by omega : i < P.length))
      rcases (hrule a' ha' Q hQM).2 _ hiM with hmem | hsee
      · obtain ⟨k,hk,he⟩ := Q.mem_support_iff_index.mp hmem
        by_cases hk0 : k=0
        · rw [hk0,Q.vertexAt_zero] at he
          exact False.elim (ha'M (he.symm ▸ hiM))
        · rw [hQidx k (by omega) hk] at he
          have he' := P.vertexAt_inj (by omega : j+k-1 ≤ P.length)
            (by omega : i ≤ P.length) he
          omega
      · obtain ⟨v,hv,hiv⟩ := hsee
        obtain ⟨k,hk,rfl⟩ := Q.mem_support_iff_index.mp hv
        by_cases hk0 : k=0
        · rw [hk0,Q.vertexAt_zero] at hiv
          exact hiv.symm
        · rw [hQidx k (by omega) hk] at hiv
          have h := (P.vertexAt_adj_iff (by omega : i ≤ P.length)
            (by omega : j+k-1 ≤ P.length)).1 hiv
          omega
    have hpenultimate (hj3 : 3 ≤ j) : G.Adj a' (P.vertexAt (j-1)) := by
      by_contra hn
      have hA := hprefix (j-2) (by omega) (by omega)
      have hB := (P.vertexAt_adj_iff (by omega : j-2 ≤ P.length)
        (by omega : j-1 ≤ P.length)).2 (Or.inl (by omega))
      have hC := (P.vertexAt_adj_iff (by omega : j-1 ≤ P.length)
        (by omega : j ≤ P.length)).2 (Or.inl (by omega))
      have hdiag : ¬ G.Adj (P.vertexAt (j-2)) (P.vertexAt j) := by
        intro h
        have := (P.vertexAt_adj_iff (by omega : j-2 ≤ P.length)
          (by omega : j ≤ P.length)).1 h
        omega
      exact hG a' (P.vertexAt (j-2))
        (P.vertexAt (j-1)) (P.vertexAt j)
        (fun h => ha'M (h.symm ▸ hP (P.vertexAt_interior (by omega) (by omega))))
        (fun h => by
          have := P.vertexAt_inj (by omega : j-2 ≤ P.length)
            (by omega : j ≤ P.length) h
          omega)
        hA hB hC hcontact.symm hn hdiag
    refine ⟨j,hjlt,Or.inr hjodd,?_⟩
    intro i hi hil
    constructor
    · intro h
      by_contra hn
      exact hlast i (by omega) (by omega) h
    · intro hij
      by_cases he : i=j
      · rwa [he]
      · by_cases he' : i+1=j
        · have hj3 : 3 ≤ j := by omega
          have hi' : i=j-1 := by omega
          rw [hi']
          exact hpenultimate hj3
        · exact hprefix i hi (by omega)
  · refine ⟨0,hpos,Or.inl rfl,?_⟩
    intro i hi hil
    exact ⟨fun h => False.elim (hex ⟨i,by omega,by omega,h⟩),
      fun h => by omega⟩

end EvenHoleFreeGraphs
