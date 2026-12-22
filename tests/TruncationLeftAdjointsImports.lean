module

import HigherToposTheory.Chapter5.TruncationLeftAdjoints

/-!
Import regression test verifying that `HigherToposTheory.Chapter5.TruncationLeftAdjoints`
exports all expected public declarations for HTT Corollary 5.5.6.22 with narrow imports.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.truncationLeftAdjointPrecomposition
  , ``HigherToposTheory.truncationLeftAdjointPrecomposition_ι
  , ``HigherToposTheory.truncationLeftAdjointPrecomposition_isFullyFaithful
  , ``HigherToposTheory.truncationLeftAdjointPrecomposition_isCategoricalEquivalence
  , ``HigherToposTheory.truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory
  ]
