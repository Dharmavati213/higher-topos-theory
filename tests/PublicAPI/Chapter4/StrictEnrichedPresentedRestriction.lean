module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

-- StrictEnrichedPresentedRestriction
example : List Lean.Name :=
  [``projectiveBifibrantRestriction_isCategoricalEquivalence_of_indexRepresentatives,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex_chunkCover]
