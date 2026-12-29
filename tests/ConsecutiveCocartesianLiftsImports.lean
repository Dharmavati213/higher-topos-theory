module

import HigherToposTheory.Chapter5.ConsecutiveCocartesianLifts

open HigherToposTheory

example : List Lean.Name := [
  ``HasCocartesianLiftsOver,
  ``consecutiveSimplexEdge,
  ``isCocartesianFibration_of_consecutive_lifts,
  ``IsCartesianFibration.isCocartesianFibration_iff_consecutive_pullbacks]
