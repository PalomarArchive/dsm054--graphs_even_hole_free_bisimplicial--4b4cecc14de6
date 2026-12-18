module

public import EvenHoleFreeGraphs.Core.ConstructionPaths
public import EvenHoleFreeGraphs.Core.PathReversal
public import EvenHoleFreeGraphs.Construction.CliqueInterfaceJoin

/-! Clique-join construction and its three exterior-path parity tests.
All sets refer to the vertex type of the joined graph. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The partition of the vertices and the adjacencies needed for the join test. -/
structure CliqueJoinData (G : SimpleGraph V) (R S T Z : Set V) : Prop where
  cover : ∀ x : V, x ∈ R ∨ x ∈ S ∨ x ∈ T ∨ x ∈ Z
  residualDisjoint : Disjoint R (S ∪ T ∪ Z)
  ST : Disjoint S T
  SZ : Disjoint S Z
  TZ : Disjoint T Z
  clique : G.IsClique (S ∪ T)
  anti : Anticomplete G T Z

/-- The three sufficient path-parity conditions. -/
structure CliqueJoinParity (G : SimpleGraph V) (R S T Z : Set V) : Prop where
  tzEven : ∀ t ∈ T, ∀ z ∈ Z, ∀ P : InducedPath G t z,
    P.interior ⊆ R → P.length%2=0
  zzOdd : ∀ z ∈ Z, ∀ z'∈Z, z≠z' → ¬ G.Adj z z' →
    ∀ P : InducedPath G z z', P.interior ⊆ R → P.length%2=1
  szOdd : ∀ s ∈ S, ∀ z ∈ Z, ¬ G.Adj s z →
    ∀ P : InducedPath G s z, P.interior ⊆ R → P.length%2=1

/-- The three sufficient rows imply the exact singleton-interface criterion.
A path whose new closure uses t can be oriented to end in Z. Its other endpoint
is either in R (prepend t), S (the sz row), or Z (the zz row).

Manuscript proof: `lem:join`.
-/
theorem CliqueJoinParity.exteriorParity {R S T Z : Set V}
    (D : CliqueJoinData G R S T Z)
    (P : CliqueJoinParity G R S T Z) :
    CliqueJoinExteriorParity G T Z := by
  classical
  intro t ht a b Q hQS hL hta htb hnew hmiss
  have hcase {a b : V} (L : InducedPath G a b)
      (hLS : L.support ⊆ Tᶜ) (hLen : 2 ≤ L.length)
      (ha : G.Adj t a ∨ a ∈ Z) (hb : b ∈ Z)
      (hclear : ∀ v ∈ L.interior, ¬ G.Adj t v ∧ v ∉ Z) :
      L.length%2=1 := by
    have hI : L.interior ⊆ R := by
      intro v hv
      have hvS : v ∈ L.support := by
        obtain ⟨i,_,_,he⟩ := hv
        exact ⟨i,he⟩
      rcases D.cover v with hr|hs|ht'|hz
      · exact hr
      · exact False.elim ((hclear v hv).1
          (D.clique (Or.inr ht) (Or.inl hs)
            (fun he => hLS hvS (he ▸ ht))))
      · exact False.elim (hLS hvS ht')
      · exact False.elim ((hclear v hv).2 hz)
    have hab := L.endpoints_nonadjacent_of_two_le hLen
    rcases D.cover a with hr|hs|ht'|hz
    · have haZ : a ∉ Z := fun h =>
        Set.disjoint_left.mp D.residualDisjoint hr (Or.inr h)
      have hta' := ha.resolve_right haZ
      obtain ⟨M,hML,hidx⟩ := L.prepend_external
        (fun h => hLS h ht) hta' (by
          intro i hi hil
          by_cases he : i=L.length
          · rw [he,L.vertexAt_last]
            exact D.anti t ht b hb
          · exact (hclear _ (L.vertexAt_interior hi (by omega))).1)
      have hMI : M.interior ⊆ R := by
        intro v hv
        obtain ⟨i,hi,hil,he⟩ := M.exists_interior_offset hv
        rw [hidx i hi (by omega)] at he
        by_cases h1 : i=1
        · rw [h1,Nat.sub_self,L.vertexAt_zero] at he
          exact he ▸ hr
        · exact he ▸ hI (L.vertexAt_interior (i:=i-1) (by omega) (by omega))
      have hpar := P.tzEven t ht b hb M hMI
      omega
    · exact P.szOdd a hs b hb hab L hI
    · exact False.elim (hLS (L.mem_support_iff_index.mpr
        ⟨0,Nat.zero_le _,L.vertexAt_zero⟩) ht')
    · exact P.zzOdd a hz b hb (L.endpoints_ne_of_pos (by omega)) hab L hI
  by_cases hb : b ∈ Z
  · exact hcase Q hQS hL hta hb hmiss
  · have ha : a ∈ Z := by
      by_contra hn
      exact hnew ⟨hta.resolve_right hn,htb.resolve_right hb⟩
    have hrev : Q.reverse.interior ⊆ Q.interior := by
      intro v hv
      obtain ⟨i,hi,hil,he⟩ := Q.reverse.exists_interior_offset hv
      have hil' : i < Q.length := hil
      rw [Q.reverse_vertexAt (by omega : i ≤ Q.length)] at he
      exact he ▸ Q.vertexAt_interior (by omega) (by omega)
    have hrevS : Q.reverse.support ⊆ Tᶜ := by
      rw [Q.reverse_support]
      exact hQS
    exact hcase Q.reverse hrevS hL htb ha
      (fun v hv => hmiss v (hrev hv))

/-- The three sufficient rows are a convenient interface to the
general clique-completion theorem.

Manuscript statement: `lem:join`.
-/
theorem cliqueJoin_evenHoleFree {R S T Z : Set V}
    (hG : EvenHoleFree G) (D : CliqueJoinData G R S T Z)
    (P : CliqueJoinParity G R S T Z) :
    EvenHoleFree (cliqueJoinGraph G T Z D.TZ) :=
  (cliqueJoin_evenHoleFree_iff_exteriorParity hG D.TZ
    (fun _ ha _ hb hne => D.clique (Or.inr ha) (Or.inr hb) hne)).2
    (P.exteriorParity D)

end EvenHoleFreeGraphs
