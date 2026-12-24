module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- StrictEnrichedChunkPresentations
example : List Lean.Name :=
  [``smallChunkNerveIso,
    ``presentedRestriction_comm,
    ``presentedLocalizedEvaluation_comp_toOriginal]
