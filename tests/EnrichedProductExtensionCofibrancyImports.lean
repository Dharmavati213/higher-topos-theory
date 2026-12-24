module

import HigherToposTheory

open HigherToposTheory.EnrichedProductReflection.Diagram

example : List Lean.Name :=
  [``extensionValueIso, ``extensionIsInitial, ``extensionFilteredColimit, ``extensionRetract,
    ``projectiveBoundaryGenerators_rlp, ``attachment_isPushout_at, ``attachment_factors,
    ``newLabels_eq_empty_iff, ``filtration, ``filtrationInclusion, ``filtrationToExtension,
    ``shiftExtension_singleton_isEmpty, ``attachmentCoefficientBoundary,
    ``filtrationTransfiniteComposition, ``coefficientFiltrationTransfiniteComposition,
    ``coefficientCellSquare_comm, ``coefficientCellInterior_covers, ``coefficientCellInterior_preimage,
    ``coefficientCellMap_projectiveCofibration, ``extension_projectivelyCofibrant_of_coefficientPushouts,
    ``coefficientPushout, ``filtrationSuccessor_projectiveCofibration, ``extension_projectivelyCofibrant]
