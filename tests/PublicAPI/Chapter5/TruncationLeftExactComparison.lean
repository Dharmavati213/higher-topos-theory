module

import HigherToposTheory

-- TruncationLeftExactComparison
example : List Lean.Name :=
  [ ``HigherToposTheory.IsLeftExact.preservesTruncatedObjects,
    ``HigherToposTheory.IsLeftExact.areHomotopic_truncation_comp,
    ``HigherToposTheory.IsLeftExact.areHomotopic_truncation_comp_ι,
    ``HigherToposTheory.IsInfinityTopos.areHomotopic_truncation_comp ]
