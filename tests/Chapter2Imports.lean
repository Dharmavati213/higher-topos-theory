module

import HigherToposTheory.Chapter2.FiberInitialSubcomplex

/-! Public names exposed by the chapter imports. -/

open HigherToposTheory

-- FiberInitialSubcomplexImports
example : List Lean.Name := [
  ``fiberInitialSubcomplex,
  ``mem_fiberInitialSubcomplex_zero,
  ``hasLiftingProperty_boundary_zero_fiberInitialProjection,
  ``exists_fiberInitialBoundaryLift_of_ambient,
  ``IsCartesianFibration.mem_fiberInitialSubcomplex_zero_iff_isHInitial,
  ``IsCartesianFibration.trivialKanFibrations_fiberInitialProjection]
