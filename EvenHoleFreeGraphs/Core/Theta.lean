module

public import EvenHoleFreeGraphs.Core.JoinedPathCertificate
public import EvenHoleFreeGraphs.Core.Connectivity

/-! Theta exclusion. Three induced paths between two nonadjacent vertices, with
pairwise disjoint and anticomplete interiors, cannot exist in an even-hole-free
graph. The connected-set version is used in the connector and clique-cover
arguments. -/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- No edges between two sets. -/
def Anticomplete (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v

/-- Two internally disjoint induced paths between the same nonadjacent
endpoints, with no edges between their interiors, form an induced hole.
The cyclic order runs along p and then backwards along q. -/
theorem two_paths_hole_exact {x y : V} (p q : InducedPath G x y)
    (hp : 2 ≤ p.length) (hq : 2 ≤ q.length)
    (hd : Disjoint p.interior q.interior)
    (ha : Anticomplete G p.interior q.interior) :
    IsHoleOfLength G (p.length + q.length) (p.support ∪ q.interior) := by
  let d := q.length - 2
  let w (j : ℕ) := q.vertexAt (j+1)
  have hdlen : d+2 = q.length := by dsimp [d]; omega
  have hwint (j : ℕ) (hj : j ≤ d) : w j ∈ q.interior := by
    exact q.vertexAt_interior (i := j+1) (by omega) (by omega)
  have hwbound (j : ℕ) (hj : j ≤ d) : j+1 ≤ q.length := by omega
  have hwinj : ∀ i ≤ d, ∀ j ≤ d, w i = w j → i = j := by
    intro i hi j hj he
    have h := q.vertexAt_inj (hwbound i hi) (hwbound j hj) he
    omega
  have hwadj : ∀ i ≤ d, ∀ j ≤ d,
      G.Adj (w i) (w j) ↔ i+1=j ∨ j+1=i := by
    intro i hi j hj
    change G.Adj (q.vertexAt (i+1)) (q.vertexAt (j+1)) ↔ _
    rw [q.vertexAt_adj_iff (hwbound i hi) (hwbound j hj)]
    omega
  have hdis : ∀ i ≤ p.length, ∀ j ≤ d, p.vertexAt i ≠ w j := by
    intro i hi j hj he
    by_cases h0 : i = 0
    · rw [h0,p.vertexAt_zero] at he
      exact q.interior_ne_left (hwint j hj) he.symm
    by_cases hm : i = p.length
    · rw [hm,p.vertexAt_last] at he
      exact q.interior_ne_right (hwint j hj) he.symm
    exact Set.disjoint_left.mp hd
      (p.vertexAt_interior (i := i) (by omega) (by omega))
      (by rw [he]; exact hwint j hj)
  have hcross : ∀ i ≤ p.length, ∀ j ≤ d,
      G.Adj (p.vertexAt i) (w j) ↔
        (i=0 ∧ j=0) ∨ (i=p.length ∧ j=d) := by
    intro i hi j hj
    by_cases h0 : i = 0
    · have hq0 := q.vertexAt_adj_iff (i := 0) (j := j+1)
        (Nat.zero_le _) (hwbound j hj)
      rw [q.vertexAt_zero] at hq0
      change G.Adj (p.vertexAt i) (q.vertexAt (j+1)) ↔ _
      rw [h0,p.vertexAt_zero,hq0]
      omega
    by_cases hm : i = p.length
    · have hql := q.vertexAt_adj_iff (i := q.length) (j := j+1)
        le_rfl (hwbound j hj)
      rw [q.vertexAt_last] at hql
      change G.Adj (p.vertexAt i) (q.vertexAt (j+1)) ↔ _
      rw [hm,p.vertexAt_last,hql]
      omega
    have hno := ha _ (p.vertexAt_interior (i := i) (by omega) (by omega))
      _ (hwint j hj)
    constructor
    · exact fun h => False.elim (hno h)
    · intro h
      omega
  have hN : 4 ≤ p.length+d+2 := by omega
  have hh := joined_paths_hole p (by omega) w d hwinj hwadj hdis hcross hN
  have he : p.length+d+2 = p.length+q.length := by omega
  rw [he] at hh
  have hset : {v | ∃ j ≤ d, w j=v} = q.interior := by
    ext v
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact hwint j hj
    · rintro ⟨i,hi,hil,he⟩
      refine ⟨i.val-1,by omega,?_⟩
      change q.vertexAt (i.val-1+1)=v
      have hidx : i.val-1+1=i.val := by omega
      rw [hidx]
      change q.vertices ⟨min i.val q.length,_⟩=v
      have hfin : (⟨min i.val q.length,by have := i.isLt; omega⟩ :
          Fin (q.length+1))=i := Fin.ext (min_eq_left (by omega))
      rw [hfin]
      exact he
  rwa [hset] at hh

/-- The existential form of the exact two-path hole certificate. -/
theorem two_paths_hole {x y : V} (p q : InducedPath G x y)
    (hp : 2 ≤ p.length) (hq : 2 ≤ q.length)
    (hd : Disjoint p.interior q.interior)
    (ha : Anticomplete G p.interior q.interior) :
    ∃ H, IsHoleOfLength G (p.length + q.length) H :=
  ⟨_,two_paths_hole_exact p q hp hq hd ha⟩


/-- A theta made of three induced paths with pairwise disjoint and
anticomplete interiors is impossible in an even-hole-free graph. -/
theorem three_paths_impossible [Fintype V] (hG : EvenHoleFree G)
    {x y : V} (p q r : InducedPath G x y)
    (hp : 2 ≤ p.length) (hq : 2 ≤ q.length) (hr : 2 ≤ r.length)
    (hpq : Disjoint p.interior q.interior)
    (hpr : Disjoint p.interior r.interior)
    (hqr : Disjoint q.interior r.interior)
    (hapq : Anticomplete G p.interior q.interior)
    (hapr : Anticomplete G p.interior r.interior)
    (haqr : Anticomplete G q.interior r.interior) : False := by
  obtain ⟨H₁, h₁⟩ := two_paths_hole p q hp hq hpq hapq
  obtain ⟨H₂, h₂⟩ := two_paths_hole p r hp hr hpr hapr
  obtain ⟨H₃, h₃⟩ := two_paths_hole q r hq hr hqr haqr
  have o₁ := hole_length_mod_two hG h₁
  have o₂ := hole_length_mod_two hG h₂
  have o₃ := hole_length_mod_two hG h₃
  omega

/-- Connected-set version of `three_paths_impossible`: three pairwise separated
connected sets cannot all contact two distinct nonadjacent vertices. -/
theorem three_connected_sets_impossible [Fintype V] (hG : EvenHoleFree G)
    {x y : V} {S T U : Set V} (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hSc : CutConnected G S) (hTc : CutConnected G T) (hUc : CutConnected G U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (haST : Anticomplete G S T) (haSU : Anticomplete G S U)
    (haTU : Anticomplete G T U)
    (hxS : HasContact G x S) (hyS : HasContact G y S)
    (hxT : HasContact G x T) (hyT : HasContact G y T)
    (hxU : HasContact G x U) (hyU : HasContact G y U) : False := by
  obtain ⟨p, hp⟩ := exists_inducedPath_through hSc hxS hyS
  obtain ⟨q, hq⟩ := exists_inducedPath_through hTc hxT hyT
  obtain ⟨r, hr⟩ := exists_inducedPath_through hUc hxU hyU
  exact three_paths_impossible hG p q r
    (p.two_le_length hne hn) (q.two_le_length hne hn) (r.two_le_length hne hn)
    (Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hST (hp hs) (hq ht))
    (Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hSU (hp hs) (hr ht))
    (Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hTU (hq hs) (hr ht))
    (fun s hs t ht => haST s (hp hs) t (hq ht))
    (fun s hs t ht => haSU s (hp hs) t (hr ht))
    (fun s hs t ht => haTU s (hq hs) t (hr ht))

/-- Separation of two sets, combining the two conditions needed by
the connected-set theta theorem. -/
def BranchSeparated (G : SimpleGraph V) (S T : Set V) : Prop :=
  Disjoint S T ∧ Anticomplete G S T

/-- Branch separation is symmetric. -/
theorem BranchSeparated.symm {S T : Set V} (h : BranchSeparated G S T) :
    BranchSeparated G T S :=
  ⟨h.1.symm, fun x hx y hy hadj => h.2 y hy x hx hadj.symm⟩

end EvenHoleFreeGraphs
