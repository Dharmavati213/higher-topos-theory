module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``weakEquivalence_strictInversionComparison, ``weakEquivalence_derivedInversionMap,
    ``enrichedInvertibility_iff_derived, ``inl_derivedInversionMap, ``inr_derivedInversionMap]
