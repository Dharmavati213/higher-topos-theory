module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceGraphSection
import HigherToposTheory.Chapter6.FunctorFamilies
import all Examples.CofilteredSliceConeComparison

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceGraphSection

/-- At the actual point-to-two-point inclusion, projecting the graph triangle's
long side to the source coordinate gives that same inclusion. -/
theorem exists_actualSliceGraphSection_finiteInclusion :
    let C := spaces.{0}
    let E := (ihom (Δ[1] : SSet.{1})).obj C
    let f : (Δ[1] : SSet.{1}) ⟶ C :=
      SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let v := functionSpaceVertexEquiv (Δ[1] : SSet.{1}) C f
    ∃ t : (Δ[2] : SSet.{1}) ⟶ (ihom E).obj E,
      stdSimplex.δ 1 ≫ t ≫ (ihom E).map (arrowEndpoint C 0) ≫ evalAtVertex v C = f := by
  intro C E f v
  obtain ⟨j, l, t, _, _, _, _, _, _, hSource, _⟩ := exists_actualSliceGraphSections.{0}
  refine ⟨t, ?_⟩
  rw [← Category.assoc (stdSimplex.δ 1), ← Category.assoc, hSource, swapFamily_evaluation]
  change (functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C f) = f
  exact Equiv.symm_apply_apply _ _

end Examples.ActualSliceGraphSection
