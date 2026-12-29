module

import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints

/-! Narrow-import regressions for HTT Corollary 5.2.2.5. -/

open HigherToposTheory

example : List Lean.Name := [
  ``IsCartesianFibration.isCocartesianFibration_iff_forall_exists_isLocallyCocartesianEdge,
  ``IsCartesianFibration.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback,
  ``IntervalCorrespondence.ofEdge,
  ``edgePullbackAdjunction,
  ``IsCartesianFibration.exists_quasicategoryAdjunction_iff,
  ``IsCartesianFibration.isCocartesianFibration_iff_forall_exists_quasicategoryAdjunction]
