module

import HigherToposTheory

open HigherToposTheory.ProjectiveYoneda

example : List Lean.Name :=
  [``realizationAdjunctionOnForgetEnrichment, ``realizationQuillenOnForgetEnrichment,
    ``realizationDerivedInverted_eq, ``exists_commonWeightedLocalization,
    ``weightedTargetHomotopyEquivalence, ``nonempty_weightedDerivedComparison,
    ``exists_commonWeightedLocalization_of_generators]
