module

import HigherToposTheory.Chapter1.EnrichedDiagramModels

open HigherToposTheory

example : List Lean.Name :=
  [``EnrichedTensors.freeEvaluationAdjunction,
   ``EnrichedFunctorCategory.isLocallyPresentable,
   ``EnrichedFunctorCategory.exists_boundedEnrichedDiagramGenerators,
   ``EnrichedFunctorCategory.exists_projectiveEnrichedDiagramModel,
   ``EnrichedFunctorCategory.exists_injectiveEnrichedDiagramModelOfGenerators]
