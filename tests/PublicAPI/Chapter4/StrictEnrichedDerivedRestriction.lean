module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- StrictEnrichedDerivedRestriction
example : List Lean.Name :=
  [``localizedEvaluation_bijective_of_cofibrant_tests,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_localizedEvaluation]
