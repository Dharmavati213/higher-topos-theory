module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProjection

/-!
# Relative fat undercategories over an inner horn

Choose a section of the product with the walking arrow over the inner horn
`Λ[2, 1]`. The result gives a Cartesian projection even over this base, which
fails the inner horn filling condition.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift snd tensorProductIsBinaryProduct)
open scoped Simplicial

namespace ParametrizedFatUndercategoryProjectionExamples

noncomputable section

private abbrev S : SSet.{0} := Λ[2, 1]
private abbrev I : SSet.{0} := Δ[1]
private abbrev q : I ⊗ S ⟶ S := snd _ _

private def sectionAt (i : Fin 2) : S ⟶ I ⊗ S :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 S)

private def diagram : Over.mk (𝟙 S) ⟶ Over.mk q := Over.homMk (sectionAt 0) (by
  simp [sectionAt, q, CartesianMonoidalCategory.lift_snd])

example : ¬ S.Quasicategory ∧ ¬ Mono q ∧
    IsCartesianFibration (ParametrizedFatUndercategory.obj diagram).hom := by
  refine ⟨not_quasicategory_horn_two_one, ?_, ?_⟩
  · intro h
    have eq : sectionAt 0 = sectionAt 1 := (cancel_mono q).1 (by
      simp [sectionAt, q, CartesianMonoidalCategory.lift_snd])
    let v : (Δ[0] : SSet.{0}) ⟶ S := yonedaEquiv.symm (innerHornTwoOneVertex 0)
    have eq' := congrArg (fun s : S ⟶ I ⊗ S ↦ yonedaEquiv (v ≫ (s ≫ fst I S))) eq
    simp only [sectionAt, CartesianMonoidalCategory.lift_fst, SSet.comp_const,
      SSet.yonedaEquiv_const, EmbeddingLike.apply_eq_iff_eq] at eq'
    exact (by decide : (0 : Fin 2) ≠ 1) eq'
  · have hK : IsCocartesianFibration (𝟙 S) := by
      change IsCartesianFibration (SSet.opFunctor.map (𝟙 S))
      rw [SSet.opFunctor.map_id]
      exact isCartesianFibration_of_isIso _
    have hq : IsCartesianFibration q :=
      isCartesianFibration_of_isPullback
        (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀)
        (MarkedSSet.isCartesianFibration_toPoint I)
    exact ParametrizedFatUndercategory.isCartesianFibration_structureMap hK diagram hq

end

end ParametrizedFatUndercategoryProjectionExamples
