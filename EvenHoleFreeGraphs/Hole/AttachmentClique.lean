module

public import EvenHoleFreeGraphs.Hole.LargeAttachmentConflict

/-! Attachment clique and the complete attachment interface, using only induced restrictions and smaller-order induction. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The large attachments form a clique under the protected-hole
counterexample hypotheses. The proof uses a direct parity detour for
clones and a replacement protector for clone–nonclone conflicts.

Manuscript statement: `lem:large-clique`.
-/
theorem large_attachments_clique {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hH : IsHole G H) (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v) :
    G.IsClique (originalK G H) := by
  have hM := hole_counterexample_connected hG hsmall hH hbad
  have heff := hole_counterexample_effective hG hsmall hH hnd hbad
  have hB := nonclone_large_clique hG hH hM heff
  have h4 := oneBase_clique hG hH hM heff
  have h5 := hat_base_unique hG hH hM heff
  have h7 (h : V) (hh : OneBase G H h) (b : V) (hb : b ∈ originalK G H) :
      G.Adj b h := oneBase_sees_large hG hH hM heff hh hb
  exact large_clique_of_sector_and_detour
    hG hsmall hH hbad hM heff hB h4 h5 h7
    (exists_hat_disjoint_oneBases hG hsmall hH hnd hbad h4 h7)

/-- Derive the attachment classification, base geometry and large-attachment
cliqueness together under the protected-hole counterexample hypotheses. -/
theorem attachment_geometry_of_counterexample {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hH : IsHole G H) (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ v ∈ antineighborhood G H, ¬ Bisimplicial G v) :
    AttachmentGeometry G H := by
  have hM := hole_counterexample_connected hG hsmall hH hbad
  have heff := hole_counterexample_effective hG hsmall hH hnd hbad
  have h4 := oneBase_clique hG hH hM heff
  have h5 := hat_base_unique hG hH hM heff
  have h7 (h : V) (hh : OneBase G H h) (b : V) (hb : b ∈ originalK G H) :
      G.Adj b h := oneBase_sees_large hG hH hM heff hh hb
  exact {
    classification := attachment_classification_of_evenHoleFree hG hH
    oneBase_clique := h4
    hat_base_unique := h5
    oneBase_sees_large := h7
    hat_base_not_oneBase := fun x y h => hat_base_not_oneBase hG hsmall hH hnd hbad h4 h5 h7 h
    large_clique := large_attachments_clique hG hsmall hH hnd hbad
  }

end EvenHoleFreeGraphs
