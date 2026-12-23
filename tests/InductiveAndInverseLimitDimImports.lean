module

import HigherToposTheory.Chapter7.InductiveAndInverseLimitDim

namespace HigherToposTheory.Tests.InductiveAndInverseLimitDimImports

example : List Lean.Name :=
  [ ``HigherToposTheory.exists_isOpen_swelling_hasCoverOrderLE
  , ``HigherToposTheory.HasFiniteCoveringDimLE.union_isClosed
  , ``HigherToposTheory.HasFiniteCoveringDimLE.iUnion_finset_isClosed
  , ``HigherToposTheory.HasCoveringDimLE.iUnion_finset_isClosed
  , ``HigherToposTheory.HasSmallInductiveDimLE
  , ``HigherToposTheory.HasLargeInductiveDimLE
  , ``HigherToposTheory.smallInductiveDim
  , ``HigherToposTheory.largeInductiveDim
  , ``HigherToposTheory.HasSmallInductiveDimLE.of_isEmpty
  , ``HigherToposTheory.HasLargeInductiveDimLE.of_isEmpty
  , ``HigherToposTheory.HasSmallInductiveDimLE.succ
  , ``HigherToposTheory.HasSmallInductiveDimLE.mono
  , ``HigherToposTheory.HasLargeInductiveDimLE.succ
  , ``HigherToposTheory.HasLargeInductiveDimLE.mono
  , ``HigherToposTheory.HasSmallInductiveDimLE.of_homeomorph
  , ``HigherToposTheory.HasLargeInductiveDimLE.of_homeomorph
  , ``HigherToposTheory.HasSmallInductiveDimLE.of_subtype
  , ``HigherToposTheory.HasLargeInductiveDimLE.of_isClosed
  , ``HigherToposTheory.smallInductiveDim_eq_bot_iff
  , ``HigherToposTheory.largeInductiveDim_eq_bot_iff
  , ``HigherToposTheory.smallInductiveDim_le_nat_iff
  , ``HigherToposTheory.largeInductiveDim_le_nat_iff
  , ``HigherToposTheory.hasSmallInductiveDimLE_iff_mathlib
  , ``HigherToposTheory.smallInductiveDim_eq_mathlib
  , ``HigherToposTheory.HasLargeInductiveDimLE.hasSmallInductiveDimLE
  , ``HigherToposTheory.smallInductiveDim_le_largeInductiveDim
  , ``HigherToposTheory.HasLargeInductiveDimLE.hasFiniteCoveringDimLE
  , ``HigherToposTheory.HasLargeInductiveDimLE.hasCoveringDimLE
  , ``HigherToposTheory.coveringDim_le_largeInductiveDim
  , ``HigherToposTheory.hasFiniteCoveringDimLE_zero_iff_hasLargeInductiveDimLE_zero
  , ``HigherToposTheory.hasSmallInductiveDimLE_zero_iff_hasLargeInductiveDimLE_zero_of_lindelof
  , ``HigherToposTheory.hasCoveringDimLE_zero_tfae_separable_metrizable
  , ``HigherToposTheory.hasCoveringDimLE_zero_tfae_compact_t2
  , ``HigherToposTheory.compactSpace_and_t2Space_of_isLimit
  , ``HigherToposTheory.hasCoveringDimLE_of_isCofilteredLimit_compactT2
  , ``HigherToposTheory.coveringDim_le_of_isCofilteredLimit_compactT2
  , ``HigherToposTheory.discreteQuotientDiagram
  , ``HigherToposTheory.discreteQuotientCone
  , ``HigherToposTheory.isLimit_discreteQuotientCone
  , ``HigherToposTheory.exists_cofilteredLimit_finiteDiscrete_of_hasCoveringDimLE_zero
  ]

end HigherToposTheory.Tests.InductiveAndInverseLimitDimImports
