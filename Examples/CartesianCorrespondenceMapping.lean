module

import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping

/-! The nondegenerate edge of the standard interval satisfies the enriched mapping-space
criterion for its identity projection. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace CartesianCorrespondenceMappingExamples

private abbrev interval : SSet := Δ[1]
private abbrev projection : interval ⟶ interval := 𝟙 interval

example : stdSimplex.δ (1 : Fin 2) ≫ projection ≠ stdSimplex.δ (0 : Fin 2) ≫ projection := by
  intro h
  have h' := congrArg (fun k : (Δ[0] : SSet) ⟶ interval ↦ SSet.yonedaEquiv k 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) h'

example (u : (correspondenceSourceFiber projection) _⦋0⦌) :
    IsIso (cartesianCorrespondencePostcompose projection projection (Category.id_comp _) u) := by
  let : InnerFibration projection := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact (isPCartesianEdge_iff_isIso_cartesianCorrespondencePostcompose projection projection
    (Category.id_comp _)).1 (isCartesianEdge_of_isIso projection projection) u

end CartesianCorrespondenceMappingExamples
