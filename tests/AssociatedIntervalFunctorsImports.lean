module

import HigherToposTheory.Chapter5.AssociatedIntervalFunctors

open HigherToposTheory

example : List Lean.Name := [
  ``IntervalCorrespondence.exists_isAssociatedRight,
  ``IntervalCorrespondence.exists_isAssociatedRight_of_isIso_source,
  ``IntervalCorrespondence.areHomotopic_of_isAssociatedRight,
  ``IntervalCorrespondence.isAssociatedRight_iff_areHomotopic]
