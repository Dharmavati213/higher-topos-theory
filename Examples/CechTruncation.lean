module

import all HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter4.WeaklyContractibleColimits

/-! The hypotheses of the universal property in HTT Proposition 6.2.3.4 are met by a constant
diagram and an identity morphism in any quasicategory. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)

/-- The constant diagram `(N(Δ)ᵒᵖ ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` at `x`. -/
private abbrev constCechDiagram :
    simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C :=
  SSet.const x

/-- Its inner cone is a colimit diagram, because `N(Δ)ᵒᵖ` is weakly contractible. -/
private theorem isColimitDiagram_constCechDiagram :
    IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ constCechDiagram x) := by
  have hInit : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    IsInitial.ofUniqueHom
      (fun y ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj y.unop))).op)
      (fun y f ↦ by
        apply Quiver.Hom.unop_inj
        exact congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hWC : IsWeaklyContractible (simplexCategoryNerve.{u}).op :=
    (isWeaklyContractible_iff_of_iso (nerveOpIso (AsSmall.{u} SimplexCategory)).symm).2
      (isWeaklyContractible_nerve_of_isInitial hInit)
  rw [SSet.comp_const]
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hWC
    (SSet.const x) (fun e ↦ isIso_homMk_const_edge x e)
    (SSet.const x) (SSet.comp_const _ _)).2
    (fun e ↦ isIso_homMk_const_edge x e)

omit [C.Quasicategory] in
private theorem target_constCechDiagram : CechTruncation.target (constCechDiagram x) = x := by
  rw [CechTruncation.target, SSet.comp_const, SSet.yonedaEquiv_const]

/-- The identity of `x`, as a morphism into the outer cone point. -/
private def idEdge : SSet.Edge x (CechTruncation.target (constCechDiagram x)) :=
  SSet.Edge.mk (C.σ 0 x) (SSet.Edge.id x).src_eq
    ((SSet.Edge.id x).tgt_eq.trans (target_constCechDiagram x).symm)

/-- Any edge represented by a degenerate simplex is a monomorphism. -/
private theorem isMonomorphism_of_edge_eq_σ {y : C _⦋0⦌} (hy : y = x) (f : SSet.Edge x y)
    (hf : f.edge = C.σ 0 x) : IsMonomorphism f := by
  subst hy
  have hEq : f = SSet.Edge.id y := SSet.Edge.ext hf
  have h : IsTruncatedMorphism (-2) f := by
    rw [isTruncatedMorphism_neg_two_iff_isIso, hEq, SSet.HomotopyCategory.homMk_id]
    infer_instance
  exact h.mono (by omega)

/-- The universal property applies to the constant diagram and the identity monomorphism. -/
example :
    Nonempty (SSet.Edge (CechTruncation.apex (constCechDiagram x))
        (overcategoryVertex (idEdge x))) ↔
      Nonempty (SSet.Edge (CechTruncation.base (constCechDiagram x) (CechTruncation.degreeVertex 0))
        (overcategoryVertex (idEdge x))) :=
  CechTruncation.nonempty_edge_apex_overcategoryVertex_iff (isColimitDiagram_constCechDiagram x)
    (isMonomorphism_of_edge_eq_σ x (target_constCechDiagram x) (idEdge x) rfl)

end

end HigherToposTheory
