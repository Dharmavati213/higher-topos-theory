module

import HigherToposTheory.Chapter7.ProductHomotopyDimension

open HigherToposTheory

example : List Lean.Name := [
  ``isQuasicategoryLeftAdjoint_piMap,
  ``isFullyFaithful_piMap,
  ``factorInclusion,
  ``isQuasicategoryLeftAdjoint_π,
  ``isLimitDiagram_pi_iff,
  ``isFinal_pi_iff,
  ``isLeftExact_pi_iff,
  ``isInfinityTopos_pi,
  ``isLeftExact_π,
  ``productGeometricMorphism,
  ``isLeftExact_and_preservesColimits_pi_iff,
  ``isEffectiveEpimorphism_pi_iff,
  ``hasTrivialHomotopyGroup_pi_iff,
  ``isNConnective_pi_iff,
  ``ConnectivityAmbient.isNConnective_id,
  ``hasHomotopyDimensionLE_pi_iff_of_connectivityAmbient,
  ``IsInfinityTopos.hasHomotopyDimensionLE_pi_iff]
