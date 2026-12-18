module

public import EvenHoleFreeGraphs.Core.PathIntervals
public import EvenHoleFreeGraphs.Core.IndexedConnector
public import EvenHoleFreeGraphs.Core.Theta

/-! Splice an external induced path into an interval of another path.
The old prefix and suffix are separated automatically by the gap.
The certificate is stated entirely in terms of contacts on supports. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Join two induced paths by an edge, with no additional cross edges.
The result retains the exact support and length. The statement allows
a singleton path on either side. -/
theorem join_induced_paths_at_edge {a x y b : V}
    (P : InducedPath G a x) (Q : InducedPath G y b)
    (hd : Disjoint P.support Q.support)
    (hcross : ∀ u ∈ P.support, ∀ v ∈ Q.support,
      G.Adj u v ↔ u=x ∧ v=y) :
    ∃ T : InducedPath G a b, T.length = P.length+Q.length+1 ∧
      T.support = P.support ∪ Q.support := by
  classical
  let L := P.length+Q.length+1
  let w (i : ℕ) := if i ≤ P.length then P.vertexAt i else Q.vertexAt (i-P.length-1)
  have hleft (i : ℕ) (hi : i ≤ P.length) : w i=P.vertexAt i := ite_eq_left hi
  have hright (i : ℕ) (hi : P.length < i) : w i=Q.vertexAt (i-P.length-1) :=
    ite_eq_right (by omega)
  have hbound (i : ℕ) (hi : i ≤ L) : i-P.length-1 ≤ Q.length := by
    dsimp [L] at hi
    omega
  have hfirst : w 0=a := (hleft 0 (Nat.zero_le _)).trans P.vertexAt_zero
  have hlast : w L=b := by
    rw [hright L (by dsimp [L]; omega)]
    have he : L-P.length-1=Q.length := by dsimp [L]; omega
    rw [he,Q.vertexAt_last]
  have hends (i j : ℕ) (hi : i ≤ P.length) (hj : j ≤ Q.length) :
      G.Adj (P.vertexAt i) (Q.vertexAt j) ↔ i=P.length ∧ j=0 := by
    rw [hcross _ (P.vertexAt_mem_support i) _ (Q.vertexAt_mem_support j)]
    constructor
    · rintro ⟨hix,hjy⟩
      exact ⟨P.vertexAt_inj hi le_rfl (hix.trans P.vertexAt_last.symm),
        Q.vertexAt_inj hj (Nat.zero_le _) (hjy.trans Q.vertexAt_zero.symm)⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨P.vertexAt_last,Q.vertexAt_zero⟩
  obtain ⟨T,hTL,hidx⟩ := exists_indexed_path_exact L w hfirst hlast
    (by
      intro i hi j hj he
      by_cases hip : i ≤ P.length <;> by_cases hjp : j ≤ P.length
      · rw [hleft i hip,hleft j hjp] at he
        exact P.vertexAt_inj hip hjp he
      · rw [hleft i hip,hright j (by omega)] at he
        exact False.elim (Set.disjoint_left.mp hd (P.vertexAt_mem_support i)
          (he.symm ▸ Q.vertexAt_mem_support (j-P.length-1)))
      · rw [hright i (by omega),hleft j hjp] at he
        exact False.elim (Set.disjoint_left.mp hd (P.vertexAt_mem_support j)
          (he ▸ Q.vertexAt_mem_support (i-P.length-1)))
      · rw [hright i (by omega),hright j (by omega)] at he
        have eq := Q.vertexAt_inj (hbound i hi) (hbound j hj) he
        omega)
    (by
      intro i hi j hj
      by_cases hip : i ≤ P.length <;> by_cases hjp : j ≤ P.length
      · rw [hleft i hip,hleft j hjp,P.vertexAt_adj_iff hip hjp]
      · rw [hleft i hip,hright j (by omega),hends i _ hip (hbound j hj)]
        omega
      · rw [hright i (by omega),hleft j hjp,G.symm.iff,
          hends j _ hjp (hbound i hi)]
        omega
      · rw [hright i (by omega),hright j (by omega),
          Q.vertexAt_adj_iff (hbound i hi) (hbound j hj)]
        omega)
  refine ⟨T,hTL,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,he⟩ := T.mem_support_iff_index.mp hv
    rw [hidx i (by omega)] at he
    by_cases hip : i ≤ P.length
    · rw [hleft i hip] at he
      exact Or.inl (he ▸ P.vertexAt_mem_support i)
    · rw [hright i (by omega)] at he
      exact Or.inr (he ▸ Q.vertexAt_mem_support (i-P.length-1))
  · rintro (hv | hv)
    · obtain ⟨i,hi,he⟩ := P.mem_support_iff_index.mp hv
      apply T.mem_support_iff_index.mpr
      refine ⟨i,by dsimp [L] at hTL; omega,?_⟩
      rw [hidx i (by dsimp [L]; omega),hleft i hi]
      exact he
    · obtain ⟨i,hi,he⟩ := Q.mem_support_iff_index.mp hv
      have hb : P.length+1+i ≤ L := by dsimp [L]; omega
      apply T.mem_support_iff_index.mpr
      refine ⟨P.length+1+i,by omega,?_⟩
      rw [hidx _ hb,hright _ (by omega)]
      have eq : P.length+1+i-P.length-1=i := by omega
      rwa [eq]

omit [Fintype V] in
/-- The subpath between indices `i ≤ j` is an induced path of length `j - i` whose
support lies in the interval `[i, j]`. -/
theorem InducedPath.exists_interval_path {a b : V} (P : InducedPath G a b)
    {i j : ℕ} (hij : i≤j) (hj : j≤P.length) :
    ∃ Q : InducedPath G (P.vertexAt i) (P.vertexAt j),
      Q.length=j-i ∧ Q.support⊆P.interval i j := by
  obtain ⟨Q,hL,hS⟩ := P.exists_reindexed_subpath_precise (j-i) (fun k => i+k)
    (by intro k hk; omega)
    (by intro k hk l hl h; omega)
    (by intro k hk l hl; omega)
    (show P.vertexAt ((fun k => i+k) 0) = P.vertexAt i by simp)
    (show P.vertexAt ((fun k => i+k) (j-i)) = P.vertexAt j by
      simp only []; rw [show i+(j-i)=j by omega])
  refine ⟨Q,hL,?_⟩
  intro z hz
  obtain ⟨k,hk,he⟩ := hS hz
  exact ⟨i+k,by omega,by omega,he⟩

omit [Fintype V] in
/-- The interior of a path is contained in its support. -/
theorem InducedPath.splice_interior_subset_support {a b : V} (P : InducedPath G a b) :
    P.interior⊆P.support := by
  rintro z ⟨i,_,_,hi⟩
  exact ⟨i,hi⟩

omit [Fintype V] in
/-- Replace the old segment from index i to index j by a path
entering an external path B at s and leaving it at t.
B is allowed to be a single vertex. -/
theorem InducedPath.splice_external_interval_retains {a b s t : V}
    (P : InducedPath G a b) (B : InducedPath G s t)
    {i j : ℕ} (hij : i+2≤j) (hj : j≤P.length)
    (hdis : Disjoint P.support B.support)
    (hleft : ∀ u∈P.interval 0 i, ∀ v∈B.support,
      G.Adj u v ↔ u=P.vertexAt i ∧ v=s)
    (hright : ∀ u∈B.support, ∀ v∈P.interval j P.length,
      G.Adj u v ↔ u=t ∧ v=P.vertexAt j) :
    ∃ Q : InducedPath G a b, Q.length=i+B.length+2+(P.length-j) ∧
      Q.support⊆(P.interval 0 i∪B.support)∪P.interval j P.length ∧
      B.support⊆Q.support := by
  obtain ⟨L,hLL,hLS⟩ := P.exists_interval_path (i := 0) (j := i)
    (Nat.zero_le _) (by omega)
  obtain ⟨R,hRL,hRS⟩ := P.exists_interval_path (i := j) (j := P.length) hj le_rfl
  have hl := P.vertexAt_zero
  have hr := P.vertexAt_last
  -- Transport only the endpoint types, preserving the lengths and support.
  have hLB : Disjoint L.support B.support :=
    hdis.mono_left (hLS.trans (P.interval_subset_support 0 i))
  obtain ⟨T,hTL,hTS⟩ := join_induced_paths_at_edge L B hLB
    (fun u hu v hv => hleft u (hLS hu) v hv)
  have hsep := P.interval_disjoint_ordered (l := 0) (r := i)
    (s := j) (t := P.length) (by omega) le_rfl
  have hanti := P.interval_anticomplete_ordered (l := 0) (r := i)
    (s := j) (t := P.length) hij le_rfl
  have hBR : Disjoint B.support R.support :=
    hdis.symm.mono_right (hRS.trans (P.interval_subset_support j P.length))
  have hTR : Disjoint T.support R.support := by
    apply Set.disjoint_left.mpr
    intro z hz hzR
    rw [hTS] at hz
    exact hz.elim (fun h => Set.disjoint_left.mp hsep (hLS h) (hRS hzR))
      (fun h => Set.disjoint_left.mp hBR h hzR)
  have htB : t∈B.support := B.mem_support_iff_index.mpr ⟨B.length,le_rfl,B.vertexAt_last⟩
  obtain ⟨Q,hQL,hQS⟩ := join_induced_paths_at_edge T R hTR (by
    intro u hu v hv
    rw [hTS] at hu
    rcases hu with hu|hu
    · exact ⟨fun h => False.elim (hanti u (hLS hu) v (hRS hv) h),
        fun h => False.elim (Set.disjoint_left.mp hLB hu (h.1.symm ▸ htB))⟩
    · exact hright u hu v (hRS hv))
  have hs : Q.support⊆(P.interval 0 i∪B.support)∪P.interval j P.length := by
    intro z hz
    rw [hQS] at hz
    rcases hz with hz|hz
    · rw [hTS] at hz
      exact Or.inl (hz.elim (fun h => Or.inl (hLS h)) Or.inr)
    · exact Or.inr (hRS hz)
  have hlen : Q.length=i+B.length+2+(P.length-j) := by omega
  have hretain : B.support⊆Q.support := by
    intro z hz
    rw [hQS,hTS]
    exact Or.inl (Or.inr hz)
  have hresult : ∃ Q' : InducedPath G (P.vertexAt 0) (P.vertexAt P.length),
      Q'.length=i+B.length+2+(P.length-j) ∧
      Q'.support⊆(P.interval 0 i∪B.support)∪P.interval j P.length ∧
      B.support⊆Q'.support := ⟨Q,hlen,hs,hretain⟩
  rw [hl,hr] at hresult
  exact hresult


omit [Fintype V] in
/-- Forget the retained-support certificate when only containment
of the resulting path is needed. -/
theorem InducedPath.splice_external_interval {a b s t : V}
    (P : InducedPath G a b) (B : InducedPath G s t)
    {i j : ℕ} (hij : i+2≤j) (hj : j≤P.length)
    (hdis : Disjoint P.support B.support)
    (hleft : ∀ u∈P.interval 0 i, ∀ v∈B.support,
      G.Adj u v ↔ u=P.vertexAt i ∧ v=s)
    (hright : ∀ u∈B.support, ∀ v∈P.interval j P.length,
      G.Adj u v ↔ u=t ∧ v=P.vertexAt j) :
    ∃ Q : InducedPath G a b, Q.length=i+B.length+2+(P.length-j) ∧
      Q.support⊆(P.interval 0 i∪B.support)∪P.interval j P.length := by
  obtain ⟨Q,hL,hS,_⟩ := P.splice_external_interval_retains B hij hj hdis hleft hright
  exact ⟨Q,hL,hS⟩

omit [Fintype V] in
/-- Realize a single vertex as a length-zero path. -/
theorem exists_singleton_path {s : V} :
    ∃ P : InducedPath G s s, P.length=0 ∧ P.support=({s} : Set V) := by
  obtain ⟨P,hL,hidx⟩ := exists_indexed_path_exact (G := G) (x := s) (y := s)
    0 (fun _ => s) rfl rfl
    (by intro i hi j hj _; omega)
    (by intro i hi j hj; have h0 : i=0 := by omega
        have h1 : j=0 := by omega
        subst i; subst j; simp)
  refine ⟨P,hL,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,he⟩ := P.mem_support_iff_index.mp hz
    have h0 : i=0 := by omega
    rw [h0,P.vertexAt_zero] at he
    exact he.symm
  · intro hz
    exact P.mem_support_iff_index.mpr ⟨0,Nat.zero_le _,P.vertexAt_zero.trans
      (show z=s from hz).symm⟩


omit [Fintype V] in
/-- Replace the interval between the first and last contacts of a
single external vertex. The retained support, retained interior and
presence of the new vertex are certified together. No condition is
needed on the contacts strictly between the two extremes. -/
theorem InducedPath.splice_singleton_extremes {a b s : V}
    (P : InducedPath G a b) {i j : ℕ}
    (hij : i+2≤j) (hj : j≤P.length) (hout : s∉P.support)
    (hiContact : G.Adj s (P.vertexAt i)) (hjContact : G.Adj s (P.vertexAt j))
    (hbounds : ∀ k ≤ P.length, G.Adj s (P.vertexAt k) → i≤k ∧ k≤j) :
    ∃ Q : InducedPath G a b, Q.length=i+2+(P.length-j) ∧
      Q.support⊆(P.interval 0 i∪({s} : Set V))∪P.interval j P.length ∧
      Q.interior⊆(P.interval 1 i∪({s} : Set V))∪P.interval j (P.length-1) ∧
      s∈Q.support := by
  obtain ⟨B,hBL,hBS⟩ := exists_singleton_path (G:=G) (s:=s)
  have hd : Disjoint P.support B.support := by
    rw [hBS]
    apply Set.disjoint_left.mpr
    intro z hz hzB
    exact hout ((show z=s from hzB) ▸ hz)
  obtain ⟨Q,hQL,hQS,hretain⟩ := P.splice_external_interval_retains B hij hj hd
    (by
      intro u hu v hv
      have he : v=s := by rw [hBS] at hv; exact hv
      subst v
      obtain ⟨l,_,hli,rfl⟩ := hu
      constructor
      · intro h
        have hl' := (hbounds l (by omega) h.symm).1
        exact ⟨congrArg P.vertexAt (by omega : l=i),rfl⟩
      · rintro ⟨h,_⟩
        rw [h]
        exact hiContact.symm)
    (by
      intro u hu v hv
      have he : u=s := by rw [hBS] at hu; exact hu
      subst u
      obtain ⟨l,hjl,hl,rfl⟩ := hv
      constructor
      · intro h
        have hl' := (hbounds l hl h).2
        exact ⟨rfl,congrArg P.vertexAt (by omega : l=j)⟩
      · rintro ⟨_,h⟩
        rw [h]
        exact hjContact)
  rw [hBS] at hQS
  have hI : Q.interior⊆(P.interval 1 i∪({s} : Set V))∪
      P.interval j (P.length-1) := by
    intro z hz
    rcases hQS (Q.splice_interior_subset_support hz) with (h|h)|h
    · obtain ⟨l,_,hl,heq⟩ := h
      have hl0 : 0 < l := by
        by_contra hn
        have he : l=0 := by omega
        rw [he,P.vertexAt_zero] at heq
        exact Q.interior_ne_left hz heq.symm
      exact Or.inl (Or.inl ⟨l,by omega,hl,heq⟩)
    · exact Or.inl (Or.inr h)
    · obtain ⟨l,hl,hlL,heq⟩ := h
      have hlt : l < P.length := by
        by_contra hn
        have he : l=P.length := by omega
        rw [he,P.vertexAt_last] at heq
        exact Q.interior_ne_right hz heq.symm
      exact Or.inr ⟨l,hl,by omega,heq⟩
  exact ⟨Q,by omega,hQS,hI,hretain (by rw [hBS]; rfl)⟩

end EvenHoleFreeGraphs
