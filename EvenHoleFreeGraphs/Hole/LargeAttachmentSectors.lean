module

public import EvenHoleFreeGraphs.Hole.PyramidReplacement

/-! The protected-sector alternative to transferring hats between
holes. The two sectors cut out by an isolated contact and a
contact edge cover the rim. Select one containing the desired
rim vertex; the other endpoint of the contact edge is omitted.
-/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Given a three-contact attachment with isolated contact a and
contact edge uv, every rim vertex s lies on a replacement hole
containing a and omitting some rim vertex. -/
theorem pyramid_conflict_protecting_sector {H : Set V} {b c a u v s : V}
    (hH : IsHole G H) (hc : CloneAt G H c a)
    (hbH : b ∉ H) (hu : u ∈ H) (hv : v ∈ H) (hs : s ∈ H)
    (hua : u ≠ a) (hva : v ≠ a) (huv : G.Adj u v)
    (hnua : ¬ G.Adj a u) (hnva : ¬ G.Adj a v)
    (hcontact : ∀ w ∈ H, G.Adj b w ↔ w=u ∨ w=v ∨ w=a) :
    ∃ Q : Set V, IsHole G Q ∧ (H \ Q).Nonempty ∧
      Q ⊆ insert b H ∧ a ∈ Q ∧ s ∈ Q := by
  classical
  obtain ⟨n,hn,f,hf,hfa,hzero,_⟩ := clone_indexing hH hc
  let z : Fin n := ⟨0,by omega⟩
  let w := arcVertex (by omega : 0<n) f
  have hz : f z=a := hzero
  have hwz : w 0=a := (arcVertex_fin _ f z).trans hz
  have hwn : w n=a := (arcVertex_end _ f).trans hwz
  have hfH (i : Fin n) : f i ∈ H := by rw [← hf]; exact ⟨i,rfl⟩
  rw [← hf] at hu hv hs
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  obtain ⟨e,he⟩ := hs
  -- Both nonisolated contacts have indices between 2 and n-2.
  have bounds (q : Fin n) (hne : f q ≠ a) (hno : ¬ G.Adj a (f q)) :
      2 ≤ q.val ∧ q.val+2 ≤ n := by
    have hq := q.isLt
    have hq0 : q.val ≠ 0 := by
      intro h
      exact hne ((congrArg f (show q=z from Fin.ext h)).trans hz)
    have hq1 : q.val ≠ 1 := by
      intro h
      apply hno
      rw [← hz]
      exact (hfa z q).2 ((cycle_adj_indices hn z q).2 (Or.inl h.symm))
    have hqn : q.val+1 ≠ n := by
      intro h
      apply hno
      rw [← hz]
      exact (hfa z q).2 ((cycle_adj_indices hn z q).2 (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))))
    omega
  have hiB := bounds i (hi.symm ▸ hua) (hi.symm ▸ hnua)
  have hjB := bounds j (hj.symm ▸ hva) (hj.symm ▸ hnva)
  have hij : G.Adj (f i) (f j) := by rwa [hi,hj]
  have horder : i.val+1=j.val ∨ j.val+1=i.val := by
    have h := (cycle_adj_indices hn i j).1 ((hfa i j).1 hij)
    omega
  let k := min i.val j.val
  have hk : 2 ≤ k ∧ k+3 ≤ n := by
    dsimp [k]
    rcases horder with h|h
    · rw [min_eq_left (by omega)]; omega
    · rw [min_eq_right (by omega)]; omega
  have hpc (q : Fin n) : G.Adj b (f q) ↔
      q.val=i.val ∨ q.val=j.val ∨ q.val=0 := by
    rw [hcontact _ (hfH q),← hi,← hj,← hz]
    constructor
    · rintro (h|h|h)
      · exact Or.inl (congrArg Fin.val (f.injective h))
      · exact Or.inr (Or.inl (congrArg Fin.val (f.injective h)))
      · exact Or.inr (Or.inr (congrArg Fin.val (f.injective h)))
    · rintro (h|h|h)
      · exact Or.inl (congrArg f (Fin.ext h))
      · exact Or.inr (Or.inl (congrArg f (Fin.ext h)))
      · exact Or.inr (Or.inr (congrArg f (Fin.ext h)))
  have hparc (m : ℕ) (hm : m ≤ n) :
      G.Adj b (w m) ↔ m=0 ∨ m=k ∨ m=k+1 ∨ m=n := by
    change G.Adj b (f (arcIndex _ m)) ↔ _
    rw [hpc,arcIndex_val]
    dsimp [k]
    rcases horder with h|h
    · rw [min_eq_left (by omega)]
      split <;> omega
    · rw [min_eq_right (by omega)]
      split <;> omega
  have hwS : w e.val=s := (arcVertex_fin _ f e).trans he
  have heN := e.isLt
  -- Choose a sector containing s. In either case its other contact is omitted.
  have close (l r aidx qidx : ℕ)
      (hspan : l+2 ≤ r) (hr : r ≤ n) (hshort : r+2 ≤ n+l)
      (hcontacts : ∀ m, l ≤ m → m ≤ r → (G.Adj b (w m) ↔ m=l ∨ m=r))
      (haidx : l ≤ aidx ∧ aidx ≤ r) (haeq : w aidx=a)
      (hse : l ≤ e.val ∧ e.val ≤ r)
      (hq : qidx<n)
      (homit : ∀ m, l ≤ m → m ≤ r → (arcIndex (by omega : 0<n) m).val ≠ qidx) :
      ∃ Q : Set V, IsHole G Q ∧ (H \ Q).Nonempty ∧
        Q ⊆ insert b H ∧ a ∈ Q ∧ s ∈ Q := by
    let Q := insert b (holeArc (by omega : 0<n) f l r)
    have hQ : IsHole G Q := closed_arc_hole hn f hf hfa hbH hspan hr hshort hcontacts
    refine ⟨Q,hQ,?_,?_,Or.inr ⟨aidx,haidx.1,haidx.2,haeq⟩,
      Or.inr ⟨e.val,hse.1,hse.2,hwS⟩⟩
    · let q : Fin n := ⟨qidx,hq⟩
      refine ⟨f q,hfH q,?_⟩
      rintro (h|⟨m,hm,hm',heq⟩)
      · exact hbH (h ▸ hfH q)
      · exact homit m hm hm' (congrArg Fin.val (f.injective heq))
    · rintro p (h|h)
      · exact Or.inl h
      · exact Or.inr (holeArc_subset _ f hf _ _ h)
  by_cases hleft : e.val ≤ k
  · refine close 0 k 0 (k+1) (by omega) (by omega) (by omega) ?hc
      ⟨le_rfl,by omega⟩ hwz ⟨by omega,hleft⟩ (by omega) ?ho
    case hc =>
      intro m hm hm'
      rw [hparc m (by omega)]
      omega
    case ho =>
      intro m hm hm'
      rw [arcIndex_val]
      split <;> omega
  · refine close (k+1) n n k (by omega) le_rfl (by omega) ?hc
      ⟨by omega,le_rfl⟩ hwn ⟨by omega,heN.le⟩ (by omega) ?ho
    case hc =>
      intro m hm hm'
      rw [hparc m hm']
      omega
    case ho =>
      intro m hm hm'
      rw [arcIndex_val]
      split <;> omega

end EvenHoleFreeGraphs
