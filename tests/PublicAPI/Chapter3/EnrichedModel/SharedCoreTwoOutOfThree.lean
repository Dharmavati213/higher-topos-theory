module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name := [
  ``ModelTestPairs.simultaneous_surjectivity_presentation,
  ``ModelTestPairs.twoOutOfThree_of_presentablePairs,
  ``SharedSmallCore.imageWeakEquivalences,
  ``SharedSmallCore.imageWeakEquivalences_twoOutOfThree,
  ``SharedSmallCore.imageWeakEquivalences_modelTests,
  ``SharedSmallCore.imageModelStructure
]
