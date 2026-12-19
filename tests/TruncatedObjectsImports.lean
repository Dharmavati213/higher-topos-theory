module

import HigherToposTheory.Chapter5.TruncatedObjects

/-!
Import regression test verifying that `HigherToposTheory.Chapter5.TruncatedObjects`
exports all expected public declarations with narrow imports. Run with
`lake env lean -DwarningAsError=true tests/TruncatedObjectsImports.lean` after building the Book.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.IsHomotopyTruncated.mono
  , ``HigherToposTheory.isHomotopyTruncated_of_isTerminal
  , ``HigherToposTheory.isHomotopyTruncated_stdSimplex_zero
  , ``HigherToposTheory.isHomotopyTruncated_of_isEmpty
  , ``HigherToposTheory.hasLiftingProperty_boundary_of_fibration_of_isHomotopyTruncated
  , ``HigherToposTheory.hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers
  , ``HigherToposTheory.isHomotopyTruncated_of_fibration_of_truncated_vertexFibers
  , ``HigherToposTheory.isHomotopyTruncated_pullback_of_fibration
  , ``HigherToposTheory.isHomotopyTruncated_pi
  , ``HigherToposTheory.kanComplex_op
  , ``HigherToposTheory.isHomotopyTruncated_op_iff
  , ``HigherToposTheory.isHomotopyTruncated_of_isLimit_nat_tower
  , ``HigherToposTheory.IsTruncatedObject
  , ``HigherToposTheory.IsDiscreteObject
  , ``HigherToposTheory.truncatedObjectProperty
  , ``HigherToposTheory.truncatedObjects
  , ``HigherToposTheory.IsTruncatedObject.mono
  , ``HigherToposTheory.isTruncatedObject_neg_two_iff_isFinal
  , ``HigherToposTheory.isTruncatedObject_neg_two_iff_isHFinal
  , ``HigherToposTheory.isTruncatedObject_iff_of_iso
  , ``HigherToposTheory.isTruncatedObject_iff_of_categoricalEquivalence
  , ``HigherToposTheory.isTruncatedObject_in_truncatedObjects
  , ``HigherToposTheory.discreteObjectsCategory
  , ``HigherToposTheory.isCategoricalEquivalence_truncatedObjects_zero_nerveUnit
  , ``HigherToposTheory.isTruncatedObject_iff_exists_boundary_extension
  , ``HigherToposTheory.IsLimitDiagram.isTruncatedObject
  , ``HigherToposTheory.IsLimitDiagram.range_le_truncatedObjects
  , ``HigherToposTheory.IsLimitDiagram.isLimitDiagram_truncatedObjects
  , ``HigherToposTheory.IsCocartesianFibration.isTruncatedObject_of_fiber_and_base
  , ``HigherToposTheory.IsCocartesianFibration.isTruncatedObject_of_correspondence_target
  , ``HigherToposTheory.IsCocartesianFibration.isTruncatedObject_in_sourceFiber_of_cartesianEdge
  , ``HigherToposTheory.IsCocartesianFibration.isTruncatedObject_in_total_of_cartesianEdge
  ]
