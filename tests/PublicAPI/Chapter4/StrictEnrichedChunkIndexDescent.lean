module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- StrictEnrichedChunkIndexDescent
example : List Lean.Name :=
  [``hasChunkRepresentativesAfterReplacement_product,
    ``presentedLocalizedEvaluation_bijective_of_indexRepresentatives]
