module

public import EvenHoleFreeGraphs.Edge.NeutralExistence
public import EvenHoleFreeGraphs.Induction.LocalProtection

/-! Neutral common support vertices and the adjacent support-pair
certificate. Domination is obtained from the shortest common connector. -/

@[expose] public section

namespace EvenHoleFreeGraphs

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A neutral common attachment for `x,y` is neutral for `y,x`. -/
theorem neutral_common_symm {x y c : V}
    (hc : c ∈ edgeCommonNeutral G x y) :
    c ∈ edgeCommonNeutral G y x :=
  ⟨edgeCommon_symm (G:=G) x y ▸ hc.1,hc.2.2,hc.2.1⟩

omit [Fintype V] in
/-- A neutral common support has no exclusive attachment contacts. -/
theorem neutral_support_misses_left {x y c s : V}
    (hG : EvenHoleFree G) (hc : c ∈ edgeCommonNeutral G x y)
    (hs : s ∈ supportIn G (edgeResidual G x y) c) :
    ¬ HasContact G s (edgeLeft G x y) := by
  rintro ⟨a,ha,hsa⟩
  have hca : c≠a := fun h => ha.2.2 (h ▸ hc.1.2.2)
  exact hc.2.1 ⟨a,ha,shared_protector_adj (squareFree_of_evenHoleFree hG)
    hs.2 (Or.inl rfl : x ∈ ({x,y} : Set V)) hca
    hc.1.2.1 ha.2.1 hs.1 hsa.symm⟩

omit [Fintype V] in
/-- A support vertex of a neutral common attachment misses the right exclusive family. -/
theorem neutral_support_misses_right {x y c s : V}
    (hG : EvenHoleFree G) (hc : c ∈ edgeCommonNeutral G x y)
    (hs : s ∈ supportIn G (edgeResidual G x y) c) :
    ¬ HasContact G s (edgeLeft G y x) :=
  neutral_support_misses_left hG (neutral_common_symm hc)
    ⟨hs.1,edgeResidual_symm (G:=G) x y ▸ hs.2⟩

/-- Two distinct neutral common attachments `c` and `e`, with adjacent support vertices `s` in `c` and `t` in `e`, where `c` misses `t` and `e` misses `s`. -/
structure NeutralSupportPair (G : SimpleGraph V) (x y c e s t : V) : Prop where
  commonC : c ∈ edgeCommonNeutral G x y
  commonE : e ∈ edgeCommonNeutral G x y
  distinct : c≠e
  nonedge : ¬ G.Adj c e
  supportS : s ∈ supportIn G (edgeResidual G x y) c
  supportT : t ∈ supportIn G (edgeResidual G x y) e
  joined : G.Adj s t
  cMissesT : ¬ G.Adj c t
  eMissesS : ¬ G.Adj e s

omit [Fintype V] in
/-- The pair with the roles of `x` and `y` exchanged. -/
theorem NeutralSupportPair.symm_protector {x y c e s t : V}
    (P : NeutralSupportPair G x y c e s t) :
    NeutralSupportPair G y x c e s t :=
  ⟨neutral_common_symm P.commonC,neutral_common_symm P.commonE,
    P.distinct,P.nonedge,
    ⟨P.supportS.1,edgeResidual_symm (G:=G) x y ▸ P.supportS.2⟩,
    ⟨P.supportT.1,edgeResidual_symm (G:=G) x y ▸ P.supportT.2⟩,
    P.joined,P.cMissesT,P.eMissesS⟩

omit [Fintype V] in
/-- The pair with `c` and `e` exchanged, and `s` and `t` exchanged. -/
theorem NeutralSupportPair.swap {x y c e s t : V}
    (P : NeutralSupportPair G x y c e s t) :
    NeutralSupportPair G x y e c t s :=
  ⟨P.commonE,P.commonC,P.distinct.symm,fun h => P.nonedge h.symm,
    P.supportT,P.supportS,P.joined.symm,P.eMissesS,P.cMissesT⟩

end EvenHoleFreeGraphs
