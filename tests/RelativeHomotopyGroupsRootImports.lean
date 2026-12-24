module

import HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.isZeroTruncation_identity_overcategory
  , ``HigherToposTheory.RelativeDiagonal
  , ``HigherToposTheory.RelativeDiagonal.edge
  , ``HigherToposTheory.selfPullbackFirstProjection
  , ``HigherToposTheory.RelativeDiagonal.piZero
  , ``HigherToposTheory.RelativeDiagonal.piZero_final_iff
  , ``HigherToposTheory.RelativeHomotopyGroup
  , ``HigherToposTheory.RelativeHomotopyGroup.IsTrivial
  , ``HigherToposTheory.RelativeHomotopyGroup.isTrivial_iff
  , ``HigherToposTheory.relativeHomotopyGroups_of_isTruncatedMorphism
  , ``HigherToposTheory.nonempty_relativeHomotopyGroup_of_cospanLimits
  ]
