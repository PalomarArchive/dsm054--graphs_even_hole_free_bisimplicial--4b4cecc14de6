module

public import EvenHoleFreeGraphs.Edge.CounterexampleData
public import EvenHoleFreeGraphs.Core.CardinalityExtrema

/-! No universal residual vertex.
Deleting a universal vertex produces a new universal vertex with
strictly more neighbours on one exclusive attachment side. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- `p` is a universal vertex of `M`: it lies in `M` and is adjacent to every other vertex of `M`. -/
def UniversalIn (G : SimpleGraph V) (M : Set V) (p : V) : Prop :=
  p∈M ∧ ∀ u∈M, u≠p → G.Adj p u

omit [Fintype V] in
/-- A proper effective attachment support certifies that the
residual has more than one vertex. -/
theorem EdgeCounterexampleData.residual_other {x y p : V}
    (D : EdgeCounterexampleData G x y) :
    (edgeResidual G x y \ ({p} : Set V)).Nonempty := by
  classical
  obtain ⟨a,ha⟩ := D.leftNonempty
  obtain ⟨s,hs,has⟩ := D.effective a (edgeLeft_attachment ha)
  obtain ⟨t,ht,hat⟩ := D.properSupport a (edgeLeft_attachment ha)
  by_cases he : s=p
  · exact ⟨t,ht,fun h => hat (((show t=p from h).trans he.symm).symm ▸ has)⟩
  · exact ⟨s,hs,he⟩

omit [Fintype V] in
/-- A vertex missed by a universal residual vertex has a clique
support, by the common-neighbour square rule. -/
theorem support_clique_of_missed_universal {M : Set V} {p z : V}
    (hG : EvenHoleFree G) (hp : UniversalIn G M p)
    (hz : z∉M) (hno : ¬ G.Adj p z) :
    G.IsClique (supportIn G M z) := by
  intro a ha b hb hne
  have hpa : p≠a := fun h => hno (h.symm ▸ ha.1.symm)
  have hpb : p≠b := fun h => hno (h.symm ▸ hb.1.symm)
  exact common_neighbors_clique_of_squareFree (squareFree_of_evenHoleFree hG)
    (fun he => hz (by simpa [he] using hp.1)) hno
      ⟨hp.2 a ha.2 hpa.symm,ha.1⟩
      ⟨hp.2 b hb.2 hpb.symm,hb.1⟩ hne

omit [Fintype V] in
/-- Nonadjacent attachment neighbours of one residual vertex are
necessarily on opposite exclusive sides. -/
theorem opposite_exclusive_of_nonadjacent {x y m d e : V}
    (hG : SquareFree G) (hm : m∈edgeResidual G x y)
    (hd : d∈attachments G ({x,y} : Set V))
    (he : e∈attachments G ({x,y} : Set V))
    (hmd : G.Adj m d) (hme : G.Adj m e)
    (hne : d≠e) (hno : ¬ G.Adj d e) :
    (d∈edgeLeft G x y ∧ e∈edgeLeft G y x) ∨
      (e∈edgeLeft G x y ∧ d∈edgeLeft G y x) := by
  have hx (hdx : G.Adj d x) (hex : G.Adj e x) : False :=
    hno (shared_protector_adj hG hm (Or.inl rfl) hne hdx hex hmd.symm hme.symm)
  have hy (hdy : G.Adj d y) (hey : G.Adj e y) : False :=
    hno (shared_protector_adj hG hm (Or.inr rfl) hne hdy hey hmd.symm hme.symm)
  rcases edge_attachment_cases hd with hd|hd|hd <;>
    rcases edge_attachment_cases he with he|he|he
  · exact False.elim (hx hd.2.1 he.2.1)
  · exact Or.inl ⟨hd,he⟩
  · exact False.elim (hx hd.2.1 he.2.1)
  · exact Or.inr ⟨he,hd⟩
  · exact False.elim (hy hd.2.1 he.2.1)
  · exact False.elim (hy hd.2.1 he.2.2)
  · exact False.elim (hx hd.2.1 he.2.1)
  · exact False.elim (hy hd.2.2 he.2.1)
  · exact False.elim (hx hd.2.1 he.2.1)

/-- A universal residual vertex's deletion-critical claw has that
vertex as its first leaf and one attachment on each exclusive side. -/
theorem EdgeCounterexampleData.universal_deletion_claw {x y p : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    (hp : UniversalIn G (edgeResidual G x y) p) :
    ∃ m∈edgeResidual G x y, ∃ d∈edgeLeft G x y, ∃ e∈edgeLeft G y x,
      ClawAt G m p d e := by
  obtain ⟨m,hm,_,_,⟨b,c,hcl⟩,_⟩ := deletion_claw_witness hG hsmall
    (Or.inr (adjacent_pair_protector D.edge)) ⟨x,Or.inl rfl⟩
    (adjacent_pair_connected D.edge) hbad hp.1.1 (D.residual_other (p:=p))
  have finish {d e : V} (hc : ClawAt G m p d e) :
      ∃ d∈edgeLeft G x y, ∃ e∈edgeLeft G y x, ClawAt G m p d e := by
    obtain ⟨hpd,hpe,hde,hmp,hmd,hme,hnpd,hnpe,hnde⟩ := id hc
    have hd : d∈attachments G ({x,y} : Set V) :=
      attachment_of_residual_neighbor hm hmd (fun hdM => hnpd (hp.2 d hdM hpd.symm))
    have he : e∈attachments G ({x,y} : Set V) :=
      attachment_of_residual_neighbor hm hme (fun heM => hnpe (hp.2 e heM hpe.symm))
    rcases opposite_exclusive_of_nonadjacent (squareFree_of_evenHoleFree hG)
      hm hd he hmd hme hde hnde with h|h
    · exact ⟨d,h.1,e,h.2,hc⟩
    · exact ⟨e,h.1,d,h.2,⟨hpe,hpd,hde.symm,hmp,hme,hmd,hnpe,hnpd,
        fun h => hnde h.symm⟩⟩
  exact ⟨m,hm,finish hcl⟩

/-- The new centre is universal because both exclusive supports
are cliques and the two-edge exclusive connector dominates M. -/
theorem EdgeCounterexampleData.universal_claw_center {x y p m d e : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hHole : HoleConclusion G)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m)
    (hp : UniversalIn G (edgeResidual G x y) p)
    (hm : m∈edgeResidual G x y)
    (hd : d∈edgeLeft G x y) (he : e∈edgeLeft G y x)
    (hc : ClawAt G m p d e) :
    UniversalIn G (edgeResidual G x y) m := by
  classical
  obtain ⟨_,_,hde,_,hmd,hme,hnpd,hnpe,hnde⟩ := hc
  have hSd := support_clique_of_missed_universal hG hp
    (attachment_outside_residual (edgeLeft_attachment hd)) hnpd
  have hSe := support_clique_of_missed_universal hG hp
    (attachment_outside_residual (edgeRight_attachment he)) hnpe
  have hdom := exclusive_two_edge_dominates hG hHole D.edge hbad hd he hm hmd.symm hme
  refine ⟨hm,?_⟩
  intro v hv hne
  rcases hdom v hv with heq|hdv|hmv|hev
  · exact False.elim (hne heq)
  · exact hSd ⟨hmd.symm,hm⟩ ⟨hdv.symm,hv⟩ hne.symm
  · exact hmv.symm
  · exact hSe ⟨hme.symm,hm⟩ ⟨hev.symm,hv⟩ hne.symm

/-- If a-p-m-e would be an exclusive induced path, its three
edges violate the even connector rule. Thus every old neighbour
on the opposite side of e is also a neighbour of m. -/
theorem exclusive_neighbor_preserved {x y p m e a : V}
    (hG : EvenHoleFree G) (hHole : HoleConclusion G) (hxy : G.Adj x y)
    (hbad : ∀ w∈edgeResidual G x y, ¬ Bisimplicial G w)
    (hp : p∈edgeResidual G x y) (hm : m∈edgeResidual G x y)
    (he : e∈edgeLeft G y x) (ha : a∈edgeLeft G x y)
    (hpa : G.Adj p a) (hpm : G.Adj p m) (hme : G.Adj m e)
    (hpe : ¬ G.Adj p e) :
    G.Adj m a := by
  classical
  by_contra hma
  have hne : a≠e := fun h => he.2.2 (h ▸ ha.2.1)
  have hno := edge_exclusive_anticomplete (squareFree_of_evenHoleFree hG) hxy a ha e he
  obtain ⟨P,hPL,hPI⟩ := exists_three_edge_path hpa.symm hpm hme
    hne (fun h => hma h.symm) hpe hno
  have hPM : P.interior⊆edgeResidual G x y := by
    rw [hPI]
    rintro z (rfl|rfl)
    · exact hp
    · exact hm
  have h := (exclusive_connector_rule hG hHole hxy hbad he a ha P hPM).1
  omega

/-- Manuscript statement: `lem:no-universal`.
-/
theorem EdgeCounterexampleData.no_universal_residual {x y : V}
    (D : EdgeCounterexampleData G x y)
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V) (hHole : HoleConclusion G)
    (hbad : ∀ m∈edgeResidual G x y, ¬ Bisimplicial G m) :
    ¬ ∃ p, UniversalIn G (edgeResidual G x y) p := by
  classical
  rintro ⟨p,hp⟩
  let U : Set V := {v | UniversalIn G (edgeResidual G x y) v}
  let A := edgeLeft G x y
  let N (v : V) := supportIn G A v
  have hUn : U.toFinset.Nonempty := ⟨p,Set.mem_toFinset.mpr hp⟩
  obtain ⟨q,hq,hmax⟩ := exists_ncard_max_member hUn N
  have hqU : UniversalIn G (edgeResidual G x y) q := (Set.mem_toFinset (s := U)).mp hq
  obtain ⟨m,hm,d,hd,e,he,hcl⟩ := D.universal_deletion_claw hG hsmall hbad hqU
  have hmU := D.universal_claw_center hG hHole hbad hqU hm hd he hcl
  obtain ⟨_,_,_,hmq,hmd,hme,hnqd,hnqe,_⟩ := hcl
  have hsub : N q⊆N m := by
    intro a ha
    exact ⟨exclusive_neighbor_preserved hG hHole D.edge hbad hqU.1 hm he ha.2
      ha.1 hmq.symm hme hnqe,ha.2⟩
  have hstrict : N q⊂N m := by
    refine ⟨hsub,?_⟩
    intro h
    exact hnqd (h (show d∈N m from ⟨hmd,hd⟩)).1
  have hlt := Set.ncard_lt_ncard hstrict (Set.toFinite _)
  have hle := hmax m (Set.mem_toFinset.mpr hmU)
  omega

end EvenHoleFreeGraphs
