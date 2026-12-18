module

public import EvenHoleFreeGraphs.Core.LocalObstructions
public import EvenHoleFreeGraphs.Core.Holes

/-! Neighbourhood obstruction dichotomy: a bad vertex has a claw or a five-wheel. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- An induced pentagon in the open neighbourhood of its centre. -/
def HasFiveWheel (G : SimpleGraph V) (a : V) : Prop :=
  ∃ H : Set V, IsHoleOfLength G 5 H ∧ H ⊆ G.neighborSet a

omit [Fintype V] in
/-- In a square-free graph a vertex that is the centre of no induced claw
and no five-wheel is bisimplicial. Relative to a nonedge `bc` in the neighbourhood, the nonneighbours
of `b` and of `c` form disjoint cliques; the remaining neighbours form a clique
by square exclusion, and each is complete to one of the first two cliques by
pentagon exclusion.

Manuscript statement: `lem:claw-wheel`.
-/
theorem bisimplicial_of_no_claw_no_fiveWheel (hG : SquareFree G)
    {a : V}
    (hclaw : ¬ ∃ b c d, ClawAt G a b c d)
    (hfive : ¬ HasFiveWheel G a) :
    Bisimplicial G a := by
  classical
  let N := G.neighborSet a
  by_cases hN : G.IsClique N
  · exact ⟨N,∅,hN,by simp,by simp [N]⟩
  have hnonedge : ∃ b ∈ N, ∃ c ∈ N, b ≠ c ∧ ¬ G.Adj b c := by
    by_contra h
    apply hN
    intro b hb c hc hbc
    by_contra hno
    exact h ⟨b,hb,c,hc,hbc,hno⟩
  obtain ⟨b,hb,c,hc,hbc,hbcno⟩ := hnonedge
  let A : Set V := {u | u∈N ∧ u≠b ∧ ¬ G.Adj b u}
  let B : Set V := {u | u∈N ∧ u≠c ∧ ¬ G.Adj c u}
  let R : Set V := N \ (A ∪ B)
  have htri (u v w : V) (hu : u∈N) (hv : v∈N) (hw : w∈N)
      (huv : u≠v) (huw : u≠w) (hvw : v≠w)
      (huv' : ¬ G.Adj u v) (huw' : ¬ G.Adj u w)
      (hvw' : ¬ G.Adj v w) : False :=
    hclaw ⟨u,v,w,huv,huw,hvw,hu,hv,hw,huv',huw',hvw'⟩
  have hAcl : G.IsClique A := by
    intro u hu v hv huv
    by_contra hno
    exact htri b u v hb hu.1 hv.1 hu.2.1.symm hv.2.1.symm huv
      hu.2.2 hv.2.2 hno
  have hBcl : G.IsClique B := by
    intro u hu v hv huv
    by_contra hno
    exact htri c u v hc hu.1 hv.1 hu.2.1.symm hv.2.1.symm huv
      hu.2.2 hv.2.2 hno
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact htri b c u hb hc hu.1 hbc hu.2.1.symm hv.2.1.symm
      hbcno hu.2.2 hv.2.2
  have hcA : c∈A := ⟨hc,hbc.symm,hbcno⟩
  have hbB : b∈B := ⟨hb,hbc,fun h => hbcno h.symm⟩
  have hRdata (r : V) (hr : r∈R) :
      r≠b ∧ r≠c ∧ G.Adj b r ∧ G.Adj c r := by
    have hrA : r∉A := fun h => hr.2 (Or.inl h)
    have hrB : r∉B := fun h => hr.2 (Or.inr h)
    have hrb : r≠b := fun h => hrB (h.symm ▸ hbB)
    have hrc : r≠c := fun h => hrA (h.symm ▸ hcA)
    refine ⟨hrb,hrc,?_,?_⟩
    · by_contra h
      exact hrA ⟨hr.1,hrb,h⟩
    · by_contra h
      exact hrB ⟨hr.1,hrc,h⟩
  have hRcl : G.IsClique R := by
    intro r hr s hs hrs
    by_contra hno
    obtain ⟨_,_,hbr,hcr⟩ := hRdata r hr
    obtain ⟨_,_,hbs,hcs⟩ := hRdata s hs
    exact hG b r c s hbc hrs
      hbr hcr.symm hcs hbs.symm hbcno hno
  have hRcomplete (r : V) (hr : r∈R) :
      (∀ u∈A, G.Adj r u) ∨ (∀ v∈B, G.Adj r v) := by
    by_contra h
    push Not at h
    obtain ⟨⟨u,hu,hru⟩,⟨v,hv,hrv⟩⟩ := h
    obtain ⟨hrb,hrc,hbr,hcr⟩ := hRdata r hr
    have huc : u≠c := by
      intro he
      exact hru (he.symm ▸ hcr.symm)
    have hvb : v≠b := by
      intro he
      exact hrv (he.symm ▸ hbr.symm)
    have huv : u≠v := by
      intro he
      exact Set.disjoint_left.mp hAB hu (he.symm ▸ hv)
    have hurb : u≠r := fun he => hr.2 (Or.inl (he ▸ hu))
    have hvrb : v≠r := fun he => hr.2 (Or.inr (he ▸ hv))
    have hcu : G.Adj c u := hAcl hcA hu huc.symm
    have hbv : G.Adj b v := hBcl hbB hv hvb.symm
    have huvAdj : G.Adj u v := by
      by_contra hn
      exact htri r u v hr.1 hu.1 hv.1 hurb.symm hvrb.symm huv
        hru hrv hn
    -- The five vertices in cyclic order b,v,u,c,r form a hole.
    let f : Fin 5 → V := fun i =>
      if i.val=0 then b else if i.val=1 then v else
        if i.val=2 then u else if i.val=3 then c else r
    have hub' : u≠b := hu.2.1
    have hvc' : v≠c := hv.2.1
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [f]
    let e : Fin 5 ↪ V := ⟨f,hf⟩
    have htable : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔
        (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
        (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
        (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
        (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨
        (i=4 ∧ j=0) ∨ (i=0 ∧ j=4) := by decide
    have hbu : ¬ G.Adj b u := hu.2.2
    have hcv : ¬ G.Adj c v := hv.2.2
    have hcb : ¬ G.Adj c b := fun h => hbcno h.symm
    have hub : ¬ G.Adj u b := fun h => hbu h.symm
    have hvc : ¬ G.Adj v c := fun h => hcv h.symm
    have hur : ¬ G.Adj u r := fun h => hru h.symm
    have hvr : ¬ G.Adj v r := fun h => hrv h.symm
    apply hfive
    refine ⟨Set.range e,⟨by decide,e,rfl,?_⟩,?_⟩
    · intro i j
      rw [htable]
      fin_cases i <;> fin_cases j <;>
        simp [e,f,hbv,hbv.symm,huvAdj,huvAdj.symm,hcu,hcu.symm,
          hcr,hcr.symm,hbr,hbr.symm,hbcno,hcb,hbu,hub,hcv,hvc,hru,hur,hrv,hvr]
    · rintro z ⟨i,rfl⟩
      change f i ∈ N
      fin_cases i <;> simp [f,hb,hc,hu.1,hv.1,hr.1]
  let L : Set V := {r | r∈R ∧ ∀ u∈A, G.Adj r u}
  let M : Set V := {r | r∈R ∧ ¬ ∀ u∈A, G.Adj r u}
  refine ⟨A∪L,B∪M,?_,?_,?_⟩
  · intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hAcl hx hy hxy
    · exact (hy.2 x hx).symm
    · exact hx.2 y hy
    · exact hRcl hx.1 hy.1 hxy
  · intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hBcl hx hy hxy
    · exact ((hRcomplete y hy.1).resolve_left hy.2 x hx).symm
    · exact (hRcomplete x hx.1).resolve_left hx.2 y hy
    · exact hRcl hx.1 hy.1 hxy
  · change N = (A∪L) ∪ (B∪M)
    ext x
    constructor
    · intro hx
      by_cases hxA : x∈A
      · exact Or.inl (Or.inl hxA)
      · by_cases hxB : x∈B
        · exact Or.inr (Or.inl hxB)
        · have hxR : x∈R := ⟨hx,fun h => h.elim hxA hxB⟩
          by_cases h : ∀ u∈A, G.Adj x u
          · exact Or.inl (Or.inr ⟨hxR,h⟩)
          · exact Or.inr (Or.inr ⟨hxR,h⟩)
    · rintro ((h | h) | (h | h))
      · exact h.1
      · exact h.1.1
      · exact h.1
      · exact h.1.1

end EvenHoleFreeGraphs
