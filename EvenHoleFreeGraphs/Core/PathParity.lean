module

public import EvenHoleFreeGraphs.Core.Theta
public import EvenHoleFreeGraphs.Core.LocalObstructions
public import EvenHoleFreeGraphs.Core.PathOperations

/-! Parity primitives for induced paths and wheel sectors. These lemmas use
neither the wheel-separation theorem nor the protected-set induction. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Two induced paths with disjoint anticomplete interiors have opposite
edge-length parity. -/
theorem two_paths_opposite_parity [Fintype V] (hG : EvenHoleFree G)
    {x y : V} (p q : InducedPath G x y)
    (hp : 2 ≤ p.length) (hq : 2 ≤ q.length)
    (hd : Disjoint p.interior q.interior)
    (ha : Anticomplete G p.interior q.interior) :
    p.length % 2 ≠ q.length % 2 := by
  obtain ⟨H, hH⟩ := two_paths_hole p q hp hq hd ha
  have hodd := hole_length_mod_two hG hH
  omega

/-- An induced two-edge path with explicitly known interior. -/
theorem exists_two_edge_path {x z y : V}
    (hxz : G.Adj x z) (hzy : G.Adj z y)
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    ∃ p : InducedPath G x y, p.length = 2 ∧ p.interior = {z} := by
  classical
  let f : Fin 3 → V := fun i =>
    if i.val = 0 then x else if i.val = 1 then z else y
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hxz.ne, hzy.ne]
  let q : InducedPath G x y := {
    length := 2
    vertices := ⟨f, hf⟩
    first := rfl
    last := rfl
    adj_iff := by
      intro i j
      have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      fin_cases i <;> fin_cases j <;>
        simp [f, hxz, hxz.symm, hzy, hzy.symm, hxy, hyx]
  }
  refine ⟨q, rfl, ?_⟩
  ext u
  constructor
  · rintro ⟨i, hi, hj, he⟩
    change i.val < 2 at hj
    have hi' : i = (1 : Fin 3) := Fin.ext (show i.val = 1 by omega)
    change f i = u at he
    rw [hi'] at he
    simpa [f, eq_comm] using he
  · intro hu
    obtain rfl := Set.mem_singleton_iff.mp hu
    exact ⟨⟨1, by show 1 < 2 + 1; omega⟩, by show 0 < 1; omega, by show 1 < 2; omega, rfl⟩

/-- An induced three-edge path with explicitly known interior. -/
theorem exists_three_edge_path {a p q b : V}
    (hap : G.Adj a p) (hpq : G.Adj p q) (hqb : G.Adj q b)
    (hne : a ≠ b) (hanq : ¬ G.Adj a q) (hpnb : ¬ G.Adj p b)
    (hanb : ¬ G.Adj a b) :
    ∃ P : InducedPath G a b, P.length = 3 ∧ P.interior = ({p,q} : Set V) := by
  classical
  have hpb : p ≠ b := fun h => hanb (h ▸ hap)
  have hqa : q ≠ a := fun h => hanb (h ▸ hqb)
  obtain ⟨P,hPL,hPI⟩ := exists_path_of_indexed_interior hne hanb
    (fun i => if i=0 then p else q) 1
    (by intro i hi j hj h; interval_cases i <;> interval_cases j <;> simp_all [hpq.ne,ne_comm])
    (by intro i hi j hj; interval_cases i <;> interval_cases j <;> simp [hpq,hpq.symm])
    (by
      intro i hi
      interval_cases i
      · exact ⟨hap.ne.symm,hpb⟩
      · exact ⟨hqa,hqb.ne⟩)
    (by intro i hi; interval_cases i <;> simp [hap,hanq])
    (by
      have hbp : ¬ G.Adj b p := fun h => hpnb h.symm
      intro i hi
      interval_cases i <;> simp [hqb.symm,hbp])
  refine ⟨P,by omega,?_⟩
  rw [hPI]
  ext z
  constructor
  · rintro ⟨i,hi,rfl⟩
    interval_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (he|he)
    · exact ⟨0,by omega,he.symm⟩
    · exact ⟨1,by omega,he.symm⟩

/-- An induced path whose two ends see an external vertex, but whose
interior misses it, is odd in an EHF graph. This includes an edge
(a short wheel sector). The explicit exterior condition prevents the
centre from coinciding with an interior vertex. -/
theorem inducedPath_sector_odd (hG : EvenHoleFree G)
    {x y z : V} (p : InducedPath G x y)
    (hp : 1 ≤ p.length) (hx : G.Adj x z) (hy : G.Adj z y)
    (hz : z ∉ p.interior)
    (hmiss : ∀ u ∈ p.interior, ¬ G.Adj z u) :
    p.length % 2 = 1 := by
  by_cases hshort : p.length = 1
  · omega
  have hlong : 2 ≤ p.length := by omega
  have hout : z ∉ p.support := by
    intro h
    obtain ⟨i,hi,he⟩ := p.mem_support_iff_index.mp h
    by_cases h0 : i=0
    · rw [h0,p.vertexAt_zero] at he
      exact hx.ne he
    by_cases hl : i=p.length
    · rw [hl,p.vertexAt_last] at he
      exact hy.ne he.symm
    exact hz (he ▸ p.vertexAt_interior (by omega) (by omega))
  have hc (i : ℕ) (hi : i ≤ p.length) :
      G.Adj (p.vertexAt i) z ↔ i=0 ∨ i=p.length := by
    by_cases h0 : i=0
    · rw [h0,p.vertexAt_zero]
      simp [hx]
    by_cases hl : i=p.length
    · rw [hl,p.vertexAt_last]
      simp [hy.symm]
    have h := hmiss _ (p.vertexAt_interior (i:=i) (by omega) (by omega))
    have hn : ¬ G.Adj (p.vertexAt i) z := fun e => h e.symm
    simp [h0,hl,hn]
  have hodd := hole_length_mod_two hG (closed_path_hole_exact p hlong hout hc)
  omega


end EvenHoleFreeGraphs
