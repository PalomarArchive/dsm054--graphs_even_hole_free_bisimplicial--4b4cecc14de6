module

public import EvenHoleFreeGraphs.Core.ClosingPathParity

/-! A short detour changes the parity of a closing route.

The two routes x-a-y and x-d-c-y need not be separated from
one another. They need only be separately clean against the
same induced path. This is the reusable closure certificate
for the adjacent-clone obstruction.
-/

@[expose] public section

namespace EvenHoleFreeGraphs

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A two-edge closure and a three-edge closure cannot both
close the same positive-length induced path without chords.
The short closure may give a triangle; its parity is still odd. -/
theorem parity_detour_impossible (hG : EvenHoleFree G)
    {x y a d c : V} (P : InducedPath G x y) (hp : 1 ≤ P.length)
    (ha : G.Adj x a) (hay : G.Adj a y)
    (hd : G.Adj x d) (hdc : G.Adj d c) (hcy : G.Adj c y)
    (hxc : ¬ G.Adj x c) (hdy : ¬ G.Adj d y)
    (haout : a ∉ P.support) (hdout : d ∉ P.support)
    (hcout : c ∉ P.support)
    (ham : ∀ v ∈ P.interior, ¬ G.Adj a v)
    (hdm : ∀ v ∈ P.interior, ¬ G.Adj d v)
    (hcm : ∀ v ∈ P.interior, ¬ G.Adj c v) : False := by
  have haI : a ∉ P.interior := by
    intro h
    obtain ⟨i,_,_,hi⟩ := h
    exact haout ⟨i,hi⟩
  have hodd := inducedPath_sector_odd hG P hp ha hay haI ham
  have hD (v : V) (hv : v ∈ P.support) : G.Adj v d ↔ v=x := by
    constructor
    · intro h
      rcases P.support_endpoint_or_interior hv with he|he|hi
      · exact he
      · exact False.elim (hdy (he ▸ h).symm)
      · exact False.elim (hdm v hi h.symm)
    · rintro rfl
      exact hd
  have hC (v : V) (hv : v ∈ P.support) : G.Adj v c ↔ v=y := by
    constructor
    · intro h
      rcases P.support_endpoint_or_interior hv with he|he|hi
      · exact False.elim (hxc (he ▸ h))
      · exact he
      · exact False.elim (hcm v hi h.symm)
    · rintro rfl
      exact hcy.symm
  have heven := path_odd_closure_even hG P hp hdc hdout hcout hD hC
  omega

omit [Fintype V] in
/-- Connected-region form of the detour obstruction. No particular
path in the region must be prescribed. -/
theorem connected_region_parity_detour_impossible (hG : EvenHoleFree G)
    {x y a d c : V} {U : Set V}
    (hU : CutConnected G U) (hx : x ∈ U) (hy : y ∈ U)
    (hne : x ≠ y)
    (ha : G.Adj x a) (hay : G.Adj a y)
    (hd : G.Adj x d) (hdc : G.Adj d c) (hcy : G.Adj c y)
    (hxc : ¬ G.Adj x c) (hdy : ¬ G.Adj d y)
    (haout : a ∉ U) (hdout : d ∉ U) (hcout : c ∉ U)
    (hmiss : ∀ v ∈ U, v ≠ x → v ≠ y →
      ¬ G.Adj a v ∧ ¬ G.Adj d v ∧ ¬ G.Adj c v) : False := by
  obtain ⟨P,hP⟩ := exists_inducedPath_in_cutConnected hU hx hy
  have hpos : 1 ≤ P.length := by
    by_contra hn
    have he : P.length=0 := by omega
    exact hne (P.vertexAt_zero.symm.trans (he ▸ P.vertexAt_last))
  have hI : ∀ v ∈ P.interior,
      ¬ G.Adj a v ∧ ¬ G.Adj d v ∧ ¬ G.Adj c v := by
    intro v hv
    have hleft := P.interior_ne_left hv
    have hright := P.interior_ne_right hv
    obtain ⟨i,_,_,hi⟩ := hv
    exact hmiss v (hP ⟨i,hi⟩) hleft hright
  exact parity_detour_impossible hG P hpos ha hay hd hdc hcy hxc hdy
    (fun h => haout (hP h)) (fun h => hdout (hP h)) (fun h => hcout (hP h))
    (fun v hv => (hI v hv).1) (fun v hv => (hI v hv).2.1) (fun v hv => (hI v hv).2.2)

end EvenHoleFreeGraphs
