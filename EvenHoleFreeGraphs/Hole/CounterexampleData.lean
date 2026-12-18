module

public import EvenHoleFreeGraphs.Hole.AttachmentClique

/-! The protected-hole attachment interface.
The structural claims are derived, not supplied as assumptions. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Original attachment classes really are attachments. -/
theorem originalX_attachment {H : Set V} {x : V}
    (hx : x ∈ originalX G H) : x ∈ attachments G H := by
  obtain ⟨h,hh⟩ := hx
  exact ⟨hh.1,h,hh.2.1,(hh.2.2 h hh.2.1).2 rfl⟩

omit [Fintype V] in
/-- A hat attachment is an attachment of `H`. -/
theorem originalY_attachment {H : Set V} {y : V}
    (hy : y ∈ originalY G H) : y ∈ attachments G H := by
  obtain ⟨a,b,hh⟩ := hy
  exact ⟨hh.1,a,hh.2.1,(hh.2.2.2.2 a hh.2.1).2 (Or.inl rfl)⟩

/-- A genuine counterexample has precisely the structural information
used by the later protected-hole argument: effective attachments,
a connected residual, the attachment geometry, and hat existence. -/
structure HoleCounterexampleData (G : SimpleGraph V) (H : Set V) : Prop where
  claims : AttachmentGeometry G H
  residualConnected : CutConnected G (antineighborhood G H)
  effective : EffectiveAttachments G H
  hats : (originalY G H).Nonempty

/-- Hat existence follows directly from base geometry and replacement
protection. With no 1-base and no hat, all attachments are nonclone
large attachments, forming a clique.

Manuscript statement: `lem:bases`.
-/
theorem exists_hat_of_attachment_geometry {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hH : IsHole G H) (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m)
    (c : AttachmentGeometry G H)
    (hM : CutConnected G (antineighborhood G H))
    (heff : EffectiveAttachments G H) :
    (originalY G H).Nonempty := by
  classical
  by_cases hbase : ∃ h, OneBase G H h
  · obtain ⟨x,s,t,hhat,_,_⟩ := exists_hat_disjoint_oneBases
      hG hsmall hH hnd hbad c.oneBase_clique c.oneBase_sees_large hbase
    exact ⟨x,s,t,hhat⟩
  · by_contra hno
    have hB : attachments G H ⊆ originalB G H := by
      intro x hx
      refine ⟨?_,?_⟩
      · rcases c.classification hx with (hx|hx)|hx
        · obtain ⟨h,hh⟩ := hx
          exact False.elim (hbase ⟨h,x,Or.inl hh⟩)
        · exact False.elim (hno ⟨x,hx⟩)
        · exact hx
      · rintro ⟨h,hh⟩
        exact hbase ⟨h,x,Or.inr hh⟩
    have hcl := nonclone_large_clique hG hH hM heff
    have hHn : H.Nonempty := by
      obtain ⟨n,hn,f,hf,_⟩ := hH
      exact ⟨f ⟨0,by omega⟩,hf ▸ (show f ⟨0,by omega⟩∈Set.range f from ⟨_,rfl⟩)⟩
    exact no_clique_attachment_boundary hG hsmall hHn hnd hbad
      (fun a ha b hb hne => hcl (hB ha) (hB hb) hne)

/-- All attachment data, derived from the smaller-order induction
hypothesis, without the deletion-witness or attachment-claw detour. -/
theorem holeCounterexampleData_of_counterexample {H : Set V}
    (hG : EvenHoleFree G) (hsmall : SmallerGraphs V)
    (hH : IsHole G H) (hnd : (antineighborhood G H).Nonempty)
    (hbad : ∀ m ∈ antineighborhood G H, ¬ Bisimplicial G m) :
    HoleCounterexampleData G H := by
  have c := attachment_geometry_of_counterexample hG hsmall hH hnd hbad
  have hM := hole_counterexample_connected hG hsmall hH hbad
  have heff := hole_counterexample_effective hG hsmall hH hnd hbad
  exact ⟨c,hM,heff,exists_hat_of_attachment_geometry hG hsmall hH hnd hbad c hM heff⟩

end EvenHoleFreeGraphs
