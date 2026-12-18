module

public import EvenHoleFreeGraphs.Construction.AnchoredRestoration
public import EvenHoleFreeGraphs.Core.ResidualComponents
public import EvenHoleFreeGraphs.Core.NeighborhoodDomination

/-! Anchored pivot restoration.
The selected set Q is a nonempty set of neighbours of a good pivot f.
If f has a neighbour missing Q, then Q is automatically a clique.
Only square exclusion is needed for the boundary arguments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {J : SimpleGraph V}

omit [Fintype V] in
/-- A nonempty set Q of neighbours of a bisimplicial pivot is a clique
if the pivot has a neighbour missing Q. All neighbours missing at least
one member of Q lie in the opposite clique, including the residual
neighbours of the pivot.

Manuscript statement: `lem:pivot-anchor`.
-/
theorem pivot_residual_clique {f : V} {Q : Set V}
    (hf : Bisimplicial J f) (hQ : Q.Nonempty)
    (hfQ : Q ⊆ J.neighborSet f)
    (hB : (J.neighborSet f ∩ antineighborhood J Q).Nonempty) :
    J.IsClique Q ∧
    J.IsClique {t | J.Adj f t ∧ ∃ q ∈ Q, t≠q ∧ ¬ J.Adj t q} ∧
    J.IsClique (J.neighborSet f ∩ antineighborhood J Q) := by
  obtain ⟨b,hbf,hbQ⟩ := hB
  obtain ⟨A,B,hA,hBcl,he⟩ := hf
  have side (C D : Set V) (hC : J.IsClique C) (hD : J.IsClique D)
      (hcov : J.neighborSet f = C ∪ D) (hb : b∈C) :
      J.IsClique Q ∧
      J.IsClique {t | J.Adj f t ∧ ∃ q ∈ Q, t≠q ∧ ¬ J.Adj t q} ∧
      J.IsClique (J.neighborSet f ∩ antineighborhood J Q) := by
    have hQD : Q ⊆ D := by
      intro q hq
      have h : q∈C∪D := by rw [← hcov]; exact hfQ hq
      exact h.resolve_left (fun hqC => hbQ.2 q hq
        (hC hb hqC (fun e => hbQ.1 (e.symm ▸ hq))))
    have hsub : {t | J.Adj f t ∧ ∃ q ∈ Q, t≠q ∧ ¬ J.Adj t q} ⊆ C := by
      intro t ht
      have h : t∈C∪D := by rw [← hcov]; exact ht.1
      refine h.resolve_right ?_
      intro htD
      obtain ⟨q,hq,hne,hno⟩ := ht.2
      exact hno (hD htD (hQD hq) hne)
    have hside : J.IsClique {t | J.Adj f t ∧ ∃ q ∈ Q, t≠q ∧ ¬ J.Adj t q} :=
      fun _ ht _ hu hne => hC (hsub ht) (hsub hu) hne
    obtain ⟨q,hq⟩ := hQ
    have hres (t : V) (ht : t∈J.neighborSet f ∩ antineighborhood J Q) :
        t ∈ {t | J.Adj f t ∧ ∃ q ∈ Q, t≠q ∧ ¬ J.Adj t q} :=
      ⟨ht.1,q,hq,fun e => ht.2.1 (e.symm ▸ hq),ht.2.2 q hq⟩
    exact ⟨fun _ ht _ hu hne => hD (hQD ht) (hQD hu) hne,
      hside,fun t ht u hu hne => hside (hres t ht) (hres u hu) hne⟩
  have hb : b∈A∪B := by rw [← he]; exact hbf
  rcases hb with hb|hb
  · exact side A B hA hBcl he hb
  · exact side B A hBcl hA (he.trans (Set.union_comm A B)) hb

omit [Fintype V] in
/-- For a residual neighbour b of the pivot, all neighbours outside
its protected component see the protected set and belong to the
closed neighbourhood of the pivot. -/
theorem pivot_boundary_closed_subset {f b : V} {Q C : Set V}
    (hJ : SquareFree J) (hfQ : Q ⊆ J.neighborSet f)
    (hfb : J.Adj f b) (hbC : b∈C)
    (hC : ProtectedRegion J Q C) :
    J.neighborSet b \ C ⊆ closedNeighborhood J f := by
  intro t ht
  by_cases htf : t=f
  · exact Or.inl htf
  · apply Or.inr
    by_contra hno
    obtain ⟨a,haQ,hta⟩ := hC.boundary_contacts_protected ht.2 ⟨b,hbC,ht.1.symm⟩
    have hba := (hC.subset hbC).2 a haQ
    have hab : a≠b := fun he => (hC.subset hbC).1 (he ▸ haQ)
    exact hJ a f b t hab (fun h => htf h.symm)
      (hfQ haQ).symm hfb ht.1 hta (fun h => hba h.symm) hno

omit [Fintype V] in
/-- The exterior boundary at a residual neighbour of a good pivot
is a clique. Nonadjacent exterior vertices have disjoint nonempty
contact sets in Q, so both belong to the missing-side clique. -/
theorem pivot_boundary_clique {f b : V} {Q C : Set V}
    (hJ : SquareFree J) (hfQ : Q ⊆ J.neighborSet f)
    (hfb : J.Adj f b) (hbC : b∈C)
    (hC : ProtectedRegion J Q C)
    (hside : J.IsClique {t | J.Adj f t ∧ ∃ q ∈ Q, t≠q ∧ ¬ J.Adj t q}) :
    J.IsClique (J.neighborSet b \ C) := by
  have hsub := pivot_boundary_closed_subset hJ hfQ hfb hbC hC
  have hneQ (t : V) (ht : t∈J.neighborSet b \ C) : t∉Q :=
    fun h => (hC.subset hbC).2 t h ht.1
  have hcontact (t : V) (ht : t∈J.neighborSet b \ C) : HasContact J t Q :=
    hC.boundary_contacts_protected ht.2 ⟨b,hbC,ht.1.symm⟩
  intro t ht u hu htu
  by_contra hn
  have htf : J.Adj f t := by
    rcases hsub ht with he|he
    · subst t
      rcases hsub hu with he|he
      · exact False.elim (htu he.symm)
      · exact False.elim (hn he)
    · exact he
  have huf : J.Adj f u := by
    rcases hsub hu with he|he
    · subst u
      exact False.elim (hn htf.symm)
    · exact he
  have hshare (a : V) (ha : a∈Q) : ¬ (J.Adj t a ∧ J.Adj u a) := by
    rintro ⟨hta,hua⟩
    exact hJ a t b u (fun he => (hC.subset hbC).1 (he ▸ ha)) htu
      hta.symm ht.1.symm hu.1 hua
      (fun h => (hC.subset hbC).2 a ha h.symm) hn
  obtain ⟨q,hq,huq⟩ := hcontact u hu
  obtain ⟨r,hr,htr⟩ := hcontact t ht
  exact hn (hside
    ⟨htf,q,hq,fun e => hneQ t ht (e.symm ▸ hq),fun h => hshare q hq ⟨h,huq⟩⟩
    ⟨huf,r,hr,fun e => hneQ u hu (e.symm ▸ hr),fun h => hshare r hr ⟨htr,h⟩⟩ htu)

omit [Fintype V] in
/-- All residual neighbours of f lie in one protected component.
Every exterior boundary at one of them is a clique inside N[f].

Manuscript statement: `lem:pivot-anchor`.
-/
theorem exists_pivot_region {f : V} {Q : Set V}
    (hJ : SquareFree J) (hf : Bisimplicial J f) (hQ : Q.Nonempty)
    (hfQ : Q ⊆ J.neighborSet f)
    (hB : (J.neighborSet f ∩ antineighborhood J Q).Nonempty) :
    ∃ C : Set V, ProtectedRegion J Q C ∧ CutConnected J C ∧
      J.neighborSet f ∩ antineighborhood J Q ⊆ C ∧
      ∀ b∈J.neighborSet f ∩ antineighborhood J Q,
        J.IsClique (J.neighborSet b \ C) ∧
        J.neighborSet b \ C ⊆ closedNeighborhood J f := by
  obtain ⟨_,hside,hcl⟩ := pivot_residual_clique hf hQ hfQ hB
  have hconn : CutConnected J (J.neighborSet f ∩ antineighborhood J Q) := by
    intro R hhit hclosed t ht
    obtain ⟨s,hs,hsR⟩ := hhit
    by_cases he : s=t
    · exact he ▸ hsR
    · exact hclosed s ⟨hs,hsR⟩ t ht (hcl hs ht he)
  obtain ⟨C,hC,hCc,hBC⟩ := exists_protected_component_containing hB hconn
    (fun _ h => h.2)
  refine ⟨C,hC,hCc,hBC,?_⟩
  intro b hb
  exact ⟨pivot_boundary_clique hJ hfQ hb.1 (hBC hb) hC hside,
    pivot_boundary_closed_subset hJ hfQ hb.1 (hBC hb) hC⟩

/-- Restore b from a restriction retaining f and every neighbour in
the protected component, provided all omitted neighbours miss the
same member of Q.

Manuscript statement: `lem:pivot-anchor`.
-/
theorem anchored_pivot_restoration {f a : V} {Q C S : Set V} {b : S}
    (hJ : SquareFree J) (hf : Bisimplicial J f)
    (hfQ : Q ⊆ J.neighborSet f)
    (hfb : J.Adj f (b : V)) (hbC : (b : V)∈C)
    (hC : ProtectedRegion J Q C)
    (ha : a∈Q) (hfS : f∈S)
    (hretain : J.neighborSet (b : V) ∩ C ⊆ S)
    (hmiss : ∀ d∈J.neighborSet (b : V) \ S, ¬ J.Adj d a)
    (hb : Bisimplicial (J.induce S) b) :
    Bisimplicial J (b : V) := by
  have hB : (J.neighborSet f ∩ antineighborhood J Q).Nonempty :=
    ⟨b,hfb,hC.subset hbC⟩
  obtain ⟨_,hside,_⟩ := pivot_residual_clique hf ⟨a,ha⟩ hfQ hB
  have hE := pivot_boundary_clique hJ hfQ hfb hbC hC hside
  have hsub := pivot_boundary_closed_subset hJ hfQ hfb hbC hC
  let D := J.neighborSet (b : V) \ S
  have hDE : D ⊆ J.neighborSet (b : V) \ C :=
    fun d hd => ⟨hd.1,fun hc => hd.2 (hretain ⟨hd.1,hc⟩)⟩
  have hDf (d : V) (hd : d∈D) : J.Adj f d := by
    rcases hsub (hDE hd) with he|he
    · exact False.elim (hd.2 (he.symm ▸ hfS))
    · exact he
  have hDside (d : V) (hd : d∈D) :
      d∈{t | J.Adj f t ∧ ∃ q ∈ Q, t≠q ∧ ¬ J.Adj t q} :=
    ⟨hDf d hd,a,ha,fun e => (hC.subset hbC).2 a ha (e ▸ hd.1),hmiss d hd⟩
  apply bisimplicial_of_single_anchor hb ⟨hfb.symm,hfS⟩
    (fun d hd e he hne => hE (hDE hd) (hDE he) hne)
    (fun d hd => (hDf d hd).symm)
  intro d hd t ht hft
  have hdt : d≠t := fun he => hd.2 (he.symm ▸ ht.2)
  by_cases htC : t∈C
  · have htQ := hC.subset htC
    exact hside (hDside d hd)
      ⟨hft,a,ha,fun he => htQ.1 (he.symm ▸ ha),htQ.2 a ha⟩ hdt
  · exact hE (hDE hd) ⟨ht.1,htC⟩ hdt

end EvenHoleFreeGraphs
