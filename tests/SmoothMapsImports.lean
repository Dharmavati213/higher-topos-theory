module

import HigherToposTheory.Chapter4.SmoothMaps

/-!
Import regression test verifying that `HigherToposTheory.Chapter4.SmoothMaps`
exports all expected public declarations with narrow imports. Run with
`lake env lean -DwarningAsError=true tests/SmoothMapsImports.lean` after building the Book.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.IsProper
  , ``HigherToposTheory.isProper_iff_smoothMaps_op
  , ``HigherToposTheory.isProper_iff_preserves_isLeftAnodyne
  , ``HigherToposTheory.isSmooth_op_iff_isProper
  , ``HigherToposTheory.isProper_op_iff_isSmooth
  , ``HigherToposTheory.isSmooth_of_isIso
  , ``HigherToposTheory.IsSmooth.comp
  , ``HigherToposTheory.IsSmooth.of_isPullback
  , ``HigherToposTheory.isSmooth_terminal_from
  , ``HigherToposTheory.isSmooth_fst
  , ``HigherToposTheory.isSmooth_snd
  , ``HigherToposTheory.isProper_of_isIso
  , ``HigherToposTheory.IsProper.comp
  , ``HigherToposTheory.IsProper.of_isPullback
  , ``HigherToposTheory.isProper_terminal_from
  , ``HigherToposTheory.isProper_fst
  , ``HigherToposTheory.isProper_snd
  , ``HigherToposTheory.isSmooth_of_isLeftFibration
  , ``HigherToposTheory.isProper_of_isRightFibration
  , ``HigherToposTheory.IsCofinal.of_isPullback_isSmooth
  , ``HigherToposTheory.IsLeftCofinal.of_isPullback_isProper
  , ``HigherToposTheory.isSmooth_of_isPushout
  , ``HigherToposTheory.isProper_of_isPushout
  , ``HigherToposTheory.isSmooth_of_isCocartesianFibration
  , ``HigherToposTheory.isProper_of_isCartesianFibration
  , ``HigherToposTheory.IsCofinal.of_isPullback_isCocartesianFibration
  , ``HigherToposTheory.IsLeftCofinal.of_isPullback_isCartesianFibration
  , ``HigherToposTheory.isCofinal_of_pullback_stdSimplex
  , ``HigherToposTheory.isCofinal_of_isCartesianFibration_of_isWeaklyContractible_fibers
  , ``HigherToposTheory.isLeftCofinal_of_isCocartesianFibration_of_isWeaklyContractible_fibers
  ]
