module

import all HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter2.LeftFibrationEquivalences

/-! The hypotheses of the universal property in HTT Proposition 6.2.3.4 are met by a constant
diagram and an identity morphism in any quasicategory, and, in the walking isomorphism, by a
constant diagram and a monomorphism that is not an identity. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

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

/-! ### A monomorphism that is not an identity -/

/-- The walking isomorphism `x₀ ≅ x₁`. -/
private abbrev walk := SSet.coherentIso.{u}

private instance : walk.{u}.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

/-- The edge `x₀ → x₁` of the walking isomorphism, into the outer cone point of the constant
diagram at `x₁`. -/
private def walkEdge : SSet.Edge coherentIso.x₀
    (CechTruncation.target (constCechDiagram (C := walk.{u}) coherentIso.x₁)) :=
  SSet.Edge.mk coherentIso.hom.edge coherentIso.hom.src_eq
    (coherentIso.hom.tgt_eq.trans (target_constCechDiagram _).symm)

/-- An edge with the underlying simplex of `x₀ → x₁` is a monomorphism, being an equivalence. -/
private theorem isMonomorphism_of_edge_eq_hom {y : walk.{u} _⦋0⦌} (hy : y = coherentIso.x₁)
    (f : SSet.Edge coherentIso.x₀ y) (hf : f.edge = coherentIso.hom.edge) : IsMonomorphism f := by
  subst hy
  have hEq : f = coherentIso.hom := SSet.Edge.ext hf
  subst hEq
  have h : IsTruncatedMorphism (-2) coherentIso.hom := by
    rw [isTruncatedMorphism_neg_two_iff_isIso,
      isIso_homMk_iff_nonempty_invStruct]
    exact ⟨coherentIso.invStructHom⟩
  exact h.mono (by omega)

/-- The universal property applies to the constant diagram at `x₁` and the non-identity
monomorphism `x₀ → x₁` of the walking isomorphism. -/
example :
    Nonempty (SSet.Edge (CechTruncation.apex (constCechDiagram (C := walk.{u}) coherentIso.x₁))
        (overcategoryVertex walkEdge)) ↔
      Nonempty (SSet.Edge (CechTruncation.base (constCechDiagram (C := walk.{u}) coherentIso.x₁)
        (CechTruncation.degreeVertex 0)) (overcategoryVertex walkEdge)) :=
  CechTruncation.nonempty_edge_apex_overcategoryVertex_iff (isColimitDiagram_constCechDiagram _)
    (isMonomorphism_of_edge_eq_hom (target_constCechDiagram _) walkEdge rfl)

end

end HigherToposTheory
