module

import HigherToposTheory.Chapter6.PullbackStableArrowClasses
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration

/-! Lifting the nonidentity edge of the walking isomorphism in the pullback subcategory. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples

noncomputable section

private abbrev walk := coherentIso.{0}

private theorem walk_kanComplex : walk.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private abbrev walkArrows : Set ((Δ[1] : SSet.{0}) ⟶ walk) := Set.univ

private def walkEdge : (Δ[1] : SSet.{0}) ⟶ walk := yonedaEquiv.symm coherentIso.hom.edge

private def identityArrows : walk ⟶ (ihom (Δ[1] : SSet.{0})).obj walk :=
  curry (snd Δ[1] walk)

private theorem walkArrowTarget : IsCartesianFibration (arrowEndpoint walk 1) := by
  let : walk.KanComplex := walk_kanComplex
  apply isCartesianFibration_of_quasicategoryIsofibrations_of_kanComplex
  rw [← show arrowEndpoints walk ≫ snd walk walk = arrowEndpoint walk 1 from lift_snd _ _]
  exact SSet.quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_arrowEndpoints _)
    (SSet.quasicategoryIsofibrations.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct walk walk)
        terminalIsTerminal) (SSet.quasicategoryIsofibrations_terminal_from walk))

/-- The actual core has an edge over the walking isomorphism, and its image is a pullback square. -/
example : ∃ e : (Δ[1] : SSet.{0}) ⟶ arrowClassPullbackSubcategory walkArrows,
    e ≫ arrowClassPullbackTarget walkArrows = walkEdge ∧
    stdSimplex.δ 1 ≫ e ≫ arrowClassPullbackTarget walkArrows ≠
      stdSimplex.δ 0 ≫ e ≫ arrowClassPullbackTarget walkArrows ∧
    IsLimitDiagram (arrowCoherentSquare (e ≫ (arrowClassPullbackSubcategory walkArrows).ι ≫
      (arrowClassFullSubcategory walkArrows).ι)) := by
  let : walk.KanComplex := walk_kanComplex
  have hX := isCartesianFibration_arrowTarget_iff_cospanLimits.1 walkArrowTarget
  have hS : IsPullbackStableArrowClass walkArrows := fun _ _ _ ↦ Set.mem_univ _
  have hfull := isCartesianFibration_arrowClassTarget hS hX
  let v := yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ walkEdge ≫ identityArrows)
  let a : (arrowClassFullSubcategory walkArrows : SSet.{0}) _⦋0⦌ := ⟨v, fun _ ↦ Set.mem_univ _⟩
  have ha : a ∈ (arrowClassPullbackSubcategory walkArrows).obj (Opposite.op ⦋0⦌) :=
    (hfull.mem_cartesianEdgeSubcomplex_iff a).2 (fun i j h ↦ by omega)
  let y : (Δ[0] : SSet.{0}) ⟶ arrowClassPullbackSubcategory walkArrows :=
    SSet.yonedaEquiv.symm ⟨a, ha⟩
  have hy : y ≫ arrowClassPullbackTarget walkArrows = stdSimplex.δ 0 ≫ walkEdge := by
    change y ≫ (arrowClassPullbackSubcategory walkArrows).ι ≫
      (arrowClassFullSubcategory walkArrows).ι ≫ arrowEndpoint walk 1 = _
    have hv : (y ≫ (arrowClassPullbackSubcategory walkArrows).ι) ≫
        (arrowClassFullSubcategory walkArrows).ι = stdSimplex.δ 0 ≫ walkEdge ≫ identityArrows := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      change (SSet.yonedaEquiv y).val.val = v
      have hyv : SSet.yonedaEquiv y = ⟨a, ha⟩ := Equiv.apply_symm_apply _ _
      rw [hyv]
    rw [← Category.assoc, ← Category.assoc, hv, Category.assoc, Category.assoc, identityArrows,
      curry_arrowEndpoint, leftCylinderEndpoint, lift_snd, Category.comp_id]
  have hr := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    (isRightFibration_arrowClassPullbackTarget hS hX)
  obtain ⟨e, _, he, _⟩ := hr.1.2 walkEdge y hy
  refine ⟨e, he, ?_, ?_⟩
  · rw [he]
    intro h
    have h' := congrArg SSet.yonedaEquiv h
    rw [walkEdge, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      coherentIso.hom.src_eq, coherentIso.hom.tgt_eq] at h'
    exact Bool.noConfusion (congrArg (fun x : ComposableArrows WalkingIso 0 ↦
      WalkingIso.equivBool (x.obj 0)) h')
  · rw [← Category.assoc]
    exact (isCartesianEdge_arrowClassTarget_iff hS hX _).1
      (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι e)

end

end HigherToposTheory.Examples
