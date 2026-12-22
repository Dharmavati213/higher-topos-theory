module

import HigherToposTheory.Chapter7.PostnikovTowerConvergence
import HigherToposTheory.Chapter7.PostnikovConvergenceCriterion
import HigherToposTheory.Chapter7.InfinityToposLimits
import HigherToposTheory.Chapter7.PostnikovTowerLimits

open HigherToposTheory

-- PostnikovTowerConvergence
example : List Lean.Name := [
  ``pretowerIndex,
  ``pretowerInclusion,
  ``pretowerEdge,
  ``pretowerEdge_comp_pretowerInclusion,
  ``pretowerCategory,
  ``towerRestriction,
  ``pretowerVertexDiagram,
  ``pretowerDiagramVertex,
  ``pretowerVertexDiagram_towerRestriction,
  ``IsPostnikovPretower,
  ``IsPostnikovTower.isPostnikovPretower,
  ``postnikovPretowerProperty,
  ``postnikovPretowers,
  ``postnikovRestriction,
  ``postnikovRestriction_ι,
  ``PostnikovTowersConverge,
  ``towerConeChart,
  ``towerCone,
  ``simplicialLeftConeDiagram_towerCone,
  ``simplicialLeftConePoint_towerCone,
  ``IsLimitTower,
  ``PostnikovCriterion]

-- PostnikovConvergenceCriterion
example : List Lean.Name := [
  ``trivialKanFibrations_postnikovRestriction,
  ``PostnikovCriterion.postnikovTowersConverge]

-- InfinityToposLimits
example : List Lean.Name := [
  ``IsInfinityTopos.admitsSmallLimits,
  ``small_pretowerIndex,
  ``IsInfinityTopos.exists_isLimitDiagram_pretower,
  ``IsInfinityTopos.postnikovTowersConverge_of_postnikovCriterion]

-- PostnikovTowerLimits
example : List Lean.Name := [
  ``pretowerVertex,
  ``towerLeg,
  ``towerStep,
  ``yonedaEquiv_symm_towerStep_edge,
  ``yonedaEquiv_symm_towerLeg_edge,
  ``towerLeg_target_eq,
  ``IsLimitTower.exists_comparison,
  ``IsInfinityTopos.isNConnective_succ_of_isLocalizationMorphism,
  ``IsInfinityTopos.isLimitTower_of_isPostnikovTower,
  ``IsInfinityTopos.postnikovCriterion_of_forall,
  ``IsInfinityTopos.postnikovTowersConverge_of_forall,
  ``LimitTowerLegsConnective,
  ``IsInfinityTopos.isPostnikovTower_of_isLimitTower,
  ``IsInfinityTopos.postnikovTowersConverge_of_limitTowerLegsConnective]
