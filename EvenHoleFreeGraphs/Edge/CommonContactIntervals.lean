module

public import EvenHoleFreeGraphs.Edge.ComponentContacts

/-! Common supports on clean exclusive connectors.
First prove the interval assertion; clique and nesting are its
two separate consequences. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- An induced path `P` from `a` to `b`, with `a` and `b` in the two exclusive families, that is clean relative to the common vertex `c`: `c` misses both ends and the interior avoids the support of `c`. -/
structure CleanExclusiveConnector {x y c a b : V}
    (G : SimpleGraph V) (P : InducedPath G a b) : Prop where
  left : a ∈ edgeLeft G x y
  right : b ∈ edgeLeft G y x
  common : c ∈ edgeCommon G x y
  leftMiss : ¬ G.Adj c a
  rightMiss : ¬ G.Adj c b
  interior : P.interior ⊆ edgeResidual G x y \ supportIn G (edgeResidual G x y) c

omit [Fintype V] in
/-- The two exclusive endpoints miss every common-support vertex. -/
theorem CleanExclusiveConnector.endpoints_miss {x y c a b s : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (hG : EvenHoleFree G) (hs : s ∈ supportIn G (edgeResidual G x y) c) :
    ¬ G.Adj a s ∧ ¬ G.Adj b s := by
  constructor
  · intro h
    exact E.leftMiss (shared_protector_adj (squareFree_of_evenHoleFree hG) hs.2
      (Or.inl rfl : x ∈ ({x,y} : Set V))
      (fun he => E.left.2.2 (he ▸ E.common.2.2)) E.common.2.1 E.left.2.1 hs.1 h)
  · intro h
    exact E.rightMiss (shared_protector_adj (squareFree_of_evenHoleFree hG) hs.2
      (Or.inr rfl : y ∈ ({x,y} : Set V))
      (fun he => E.right.2.2 (he ▸ E.common.2.1)) E.common.2.2 E.right.2.1 hs.1 h)

omit [Fintype V] in
/-- The path is disjoint from the support of `c`. -/
theorem CleanExclusiveConnector.disjoint_support {x y c a b : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P) :
    Disjoint P.support (supportIn G (edgeResidual G x y) c) := by
  apply Set.disjoint_left.mpr
  intro s hs hsc
  rcases P.support_endpoint_or_interior hs with he|he|he
  · exact attachment_outside_residual (edgeLeft_attachment E.left) (he ▸ hsc.2)
  · exact attachment_outside_residual (edgeRight_attachment E.right) (he ▸ hsc.2)
  · exact (E.interior he).2 hsc

omit [Fintype V] in
/-- A first-contact segment closed via its protector, c and s
must have odd length. The same lemma is used at either end. -/
theorem clean_contact_segment_odd {x y c a t s : V}
    (hG : EvenHoleFree G) (ha : a ∈ edgeLeft G x y) (hc : c ∈ edgeCommon G x y)
    (hca : ¬ G.Adj c a) (hs : s ∈ supportIn G (edgeResidual G x y) c)
    (Q : InducedPath G a t) (hL : 1 ≤ Q.length)
    (hS : Q.support ⊆ insert a (edgeResidual G x y \ supportIn G (edgeResidual G x y) c))
    (hcontact : ∀ z ∈ Q.support, G.Adj z s ↔ z=t) :
    Q.length%2=1 := by
  have hx : x ∉ Q.support := by
    intro h
    rcases hS h with h|h
    · exact ha.2.1.ne h.symm
    · exact (edgeResidual_data h.1).1 rfl
  have hc' : c ∉ Q.support := by
    intro h
    rcases hS h with h|h
    · exact ha.2.2 (h ▸ hc.2.2)
    · exact attachment_outside_residual (edgeCommon_attachment hc) h.1
  have hs' : s ∉ Q.support := by
    intro h
    rcases hS h with h|h
    · exact attachment_outside_residual (edgeLeft_attachment ha) (h ▸ hs.2)
    · exact h.2 hs
  exact path_even_closure_odd hG Q hL hc.2.1.symm hs.1
    (fun h => (edgeResidual_data hs.2).1 h.symm)
    (fun h => (edgeResidual_data hs.2).2.2.1 h.symm)
    hx hc' hs'
    (by
      intro z hz
      constructor
      · intro h
        rcases hS hz with h'|h'
        · exact h'
        · exact False.elim ((edgeResidual_data h'.1).2.2.1 h)
      · intro h
        exact h.symm ▸ ha.2.1)
    hcontact
    (by
      intro z hz h
      rcases hS hz with h'|h'
      · exact hca (h' ▸ h).symm
      · exact h'.2 ⟨h.symm,h'.1⟩)

/-- Every support vertex has first and last contacts at odd
interior indices. No interval assertion is assumed here.

Manuscript statement: `lem:common-intervals`.
-/
theorem CleanExclusiveConnector.contact_extremes {x y c a b s : V}
    {P : InducedPath G a b} (E : CleanExclusiveConnector (x:=x) (y:=y) (c:=c) G P)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ m ∈ edgeResidual G x y, ¬ Bisimplicial G m)
    (hs : s ∈ supportIn G (edgeResidual G x y) c) :
    ∃ i j, 0 < i ∧ i ≤ j ∧ j < P.length ∧ i%2=1 ∧ j%2=1 ∧
      G.Adj s (P.vertexAt i) ∧ G.Adj s (P.vertexAt j) ∧
      (∀ k ≤ P.length, G.Adj s (P.vertexAt k) → i ≤ k ∧ k ≤ j) := by
  classical
  have hPM : P.interior ⊆ edgeResidual G x y := fun _ h => (E.interior h).1
  have hRule := exclusive_connector_rule hG hHole hxy hbad E.right a E.left P hPM
  have hm := E.endpoints_miss hG hs
  have hd := E.disjoint_support
  have hcontact : HasContact G s P.support :=
    (hRule.2 s hs.2).resolve_left (fun h => Set.disjoint_left.mp hd h hs)
  obtain ⟨i,j,hi0,hij,hjL,hic,hjcontact,hbounds⟩ :=
    P.interior_contact_extremes hcontact (fun h => hm.1 h.symm) (fun h => hm.2 h.symm)
  have hi : i ≤ P.length ∧ G.Adj s (P.vertexAt i) := ⟨by omega,hic⟩
  have hmin (k : ℕ) (hk : k ≤ P.length) (h : G.Adj s (P.vertexAt k)) : i ≤ k :=
    (hbounds k hk h).1
  have hmax (k : ℕ) (hk : k ≤ P.length) (h : G.Adj s (P.vertexAt k)) : k ≤ j :=
    (hbounds k hk h).2
  obtain ⟨L,hLL,hLS⟩ := P.exists_reindexed_subpath_precise i id
    (by intro k hk; exact hk.trans hi.1)
    (by intro k hk l hl h; exact h)
    (by intro k hk l hl; rfl)
    P.vertexAt_zero rfl
  obtain ⟨R,hRL,hRS⟩ := P.exists_reindexed_subpath_precise (P.length-j)
    (fun k => P.length-k)
    (by intro k hk; omega)
    (by intro k hk l hl h; omega)
    (by intro k hk l hl; omega)
    (by simpa using P.vertexAt_last)
    (by rw [show P.length-(P.length-j)=j by omega])
  have hLS' : L.support ⊆ insert a (edgeResidual G x y \ supportIn G (edgeResidual G x y) c) := by
    intro z hz
    obtain ⟨k,hk,he⟩ := hLS hz
    change P.vertexAt k=z at he
    by_cases h0 : k=0
    · rw [h0,P.vertexAt_zero] at he
      exact Or.inl he.symm
    · exact Or.inr (he ▸ E.interior (P.vertexAt_interior (by omega) (by omega)))
  have hRS' : R.support ⊆ insert b (edgeResidual G y x \ supportIn G (edgeResidual G y x) c) := by
    intro z hz
    obtain ⟨k,hk,he⟩ := hRS hz
    by_cases h0 : k=0
    · rw [h0,Nat.sub_zero,P.vertexAt_last] at he
      exact Or.inl he.symm
    · have h := E.interior (P.vertexAt_interior (i:=P.length-k) (by omega) (by omega))
      rw [← edgeResidual_symm (G:=G) x y]
      exact Or.inr (he ▸ h)
  have hiOdd := clean_contact_segment_odd hG E.left E.common E.leftMiss hs L
    (by omega) hLS' (by
      intro z hz
      obtain ⟨k,hk,he⟩ := hLS hz
      change P.vertexAt k=z at he
      constructor
      · intro h
        have hk' := hmin k (by omega) (he.symm ▸ h.symm)
        have e : k=i := by omega
        exact he.symm.trans (congrArg P.vertexAt e)
      · intro h
        exact h.symm ▸ hi.2.symm)
  have hc' : c ∈ edgeCommon G y x :=
    ⟨fun h => E.common.1 (h.elim Or.inr Or.inl),E.common.2.2,E.common.2.1⟩
  have hs' : s ∈ supportIn G (edgeResidual G y x) c := by
    rw [← edgeResidual_symm (G:=G) x y]
    exact hs
  have hjOdd := clean_contact_segment_odd hG E.right hc' E.rightMiss hs' R
    (by omega) hRS' (by
      intro z hz
      obtain ⟨k,hk,he⟩ := hRS hz
      constructor
      · intro h
        have hk' := hmax (P.length-k) (by omega) (he.symm ▸ h.symm)
        have e : P.length-k=j := by omega
        exact he.symm.trans (congrArg P.vertexAt e)
      · intro h
        exact h.symm ▸ hjcontact.symm)
  exact ⟨i,j,hi0,hij,hjL,by omega,by omega,hi.2,hjcontact,
    fun k hk h => ⟨hmin k hk h,hmax k hk h⟩⟩

end EvenHoleFreeGraphs
