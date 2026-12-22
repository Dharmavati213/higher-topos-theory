module

import HigherToposTheory.Chapter5.TruncatedKanDiagonal

/-!
Import regression test verifying that `HigherToposTheory.Chapter5.TruncatedKanDiagonal`
exports all expected public declarations for HTT Lemma 5.5.6.17 with narrow imports.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.isHomotopyTruncated_sub_two_iff_simplicialGeometricWeakEquivalences_functorDiagonal_boundary
  , ``HigherToposTheory.isHomotopyTruncated_iff_simplicialGeometricWeakEquivalences_functorDiagonal_boundary
  , ``HigherToposTheory.isHomotopyTruncated_sub_two_iff_hasSimplicialHomotopyInverse_functorDiagonal_boundary
  , ``HigherToposTheory.isHomotopyTruncated_iff_hasSimplicialHomotopyInverse_functorDiagonal_boundary
  ]
