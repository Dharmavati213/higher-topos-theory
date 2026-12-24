module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- StrictEnrichedChunkEvaluationDescent
example : List Lean.Name :=
  [``presentedLocalizedEvaluation_injective_of_replacement,
    ``presentedLocalizedEvaluation_surjective_of_descent,
    ``hasChunkRepresentativesAfterReplacement_of_surjective]
