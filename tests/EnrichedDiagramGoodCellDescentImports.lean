module

import HigherToposTheory.Chapter1.EnrichedDiagramGoodCellDescent

open HigherToposTheory

example : List Lean.Name :=
  [``EnrichedFunctorCategory.exists_enrichedPresentabilityRank,
   ``EnrichedFunctorCategory.exists_enrichedStageAction,
   ``EnrichedFunctorCategory.exists_enrichedStageAction_extending,
   ``EnrichedFunctorCategory.exists_enrichedStageActions,
   ``EnrichedFunctorCategory.GoodCellSlice.fromSource_toTarget]
