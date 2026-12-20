module

import HigherToposTheory.Chapter2.ContravariantModelCategory
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# The covariant and contravariant structures differ over the interval

The initial endpoint inclusion over `Δ[1]` is a covariant equivalence
because it is left anodyne. Its identity cannot extend across the interval
into the right fibration given by the same endpoint inclusion, so the map
is not a contravariant equivalence.
-/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (leftAnodyneExtensions_initialVertex)
open scoped Simplicial

universe u

namespace ContravariantModelCategoryExamples

private abbrev endpoint : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private abbrev endpointOver :
    Over.mk endpoint.{u} ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
  Over.homMk endpoint (Category.comp_id _)

example : covariantHEquivalences (Δ[1] : SSet.{u}) endpointOver ∧
    ¬ contravariantHEquivalences (Δ[1] : SSet.{u}) endpointOver := by
  have hleft : IsLeftAnodyne endpoint.{u} := by
    apply (isLeftAnodyne_iff_leftAnodyneExtensions _).2
    have hδ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
      apply SimplexCategory.Hom.ext_zero_left
      rfl
    have hmap : endpoint.{u} =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := congrArg stdSimplex.map hδ
    exact hmap ▸ leftAnodyneExtensions_initialVertex.{u} 1
  refine ⟨covariantHEquivalences_of_isLeftAnodyne endpointOver hleft, fun h ↦ ?_⟩
  let : Mono endpointOver.{u}.left := mono_of_isLeftAnodyne hleft
  obtain ⟨l, _⟩ := extends_into_rightFibration_of_contravariantHEquivalence endpointOver h
    rightFibrations_initialEndpoint (𝟙 (Over.mk endpoint))
  have hw : l.left ≫ endpoint = 𝟙 (Δ[1] : SSet.{u}) := Over.w l
  change l.left ≫ stdSimplex.δ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) at hw
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const] at hw
  have e := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 1) hw
  change (0 : Fin 2) = 1 at e
  exact (by decide : (0 : Fin 2) ≠ 1) e

end ContravariantModelCategoryExamples
