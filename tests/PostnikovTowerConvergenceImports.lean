module

import HigherToposTheory.Chapter7.PostnikovTowerConvergence
import HigherToposTheory.Chapter7.PostnikovConvergenceCriterion
import HigherToposTheory.Chapter7.InfinityToposLimits
import HigherToposTheory.Chapter7.PostnikovTowerLimits
import HigherToposTheory.Chapter7.PostnikovTowerShift
import HigherToposTheory.Chapter7.PostnikovTowerLifts
import HigherToposTheory.Chapter7.PostnikovDiagonalTower
import HigherToposTheory.Chapter7.PostnikovDiagonalConnectivity
import HigherToposTheory.Chapter7.PostnikovDiagonalSteps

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

-- PostnikovTowerShift
example : List Lean.Name := [
  ``natShift,
  ``postnikovPosetShift,
  ``postnikovShift,
  ``pretowerShift,
  ``postnikovShift_app_top,
  ``postnikovShift_app_nat,
  ``postnikovTopToNatEdge_comp_postnikovShift,
  ``postnikovNatToNatEdge_comp_postnikovShift,
  ``shiftTower,
  ``IsLimitTower.shift,
  ``isNConnective_congr_edge,
  ``isNConnective_towerLeg_shift_iff,
  ``isNConnective_towerStep_shift_iff,
  ``LimitTowerBaseConnective,
  ``limitTowerLegsConnective_of_forall_limitTowerBaseConnective,
  ``IsInfinityTopos.postnikovTowersConverge_of_limitTowerBaseConnective]

-- PostnikovTowerLifts
example : List Lean.Name := [
  ``natSpineOpEdge,
  ``natSpineOpEdge_target_source,
  ``natSpineOp_hom_ext,
  ``natSpineOpEdge_comp_opFunctor_map,
  ``exists_join_natSpineOp_of_cells,
  ``IsLimitTower.exists_lift,
  ``homMk_towerLeg_succ_comp_towerStep,
  ``HasNConnectiveLifts,
  ``HasHomotopyDimensionLE.hasNConnectiveLifts,
  ``limitTowerBaseConnective_zero_of_covers]

-- PostnikovDiagonalTower
example : List Lean.Name := [
  ``postnikovTopHomotopy,
  ``towerTopEdge,
  ``diagonalTowerCospan,
  ``diagonalTowerCospan_comp_evalAtVertex,
  ``IsLimitTower.exists_diagonalTower,
  ``diagonalConeCollapse,
  ``IsLimitDiagram.exists_coneMorphism,
  ``IsLimitTower.exists_diagonalTower_leg_of_cone,
  ``IsLimitTower.exists_diagonalTower_leg]

-- PostnikovDiagonalConnectivity
example : List Lean.Name := [
  ``isNConnective_succ_iff_of_diagonalCone,
  ``IsLimitTower.exists_diagonalTower_isNConnective_succ_iff,
  ``DiagonalTowerStepsConnective,
  ``limitTowerBaseConnective_succ,
  ``forall_limitTowerBaseConnective,
  ``IsInfinityTopos.exists_isLimitDiagram_horn22,
  ``IsInfinityTopos.postnikovTowersConverge_of_covers]

-- PostnikovDiagonalSteps
example : List Lean.Name := [
  ``IsLimitDiagram.nonempty_iso_coneVertex,
  ``diagonalStepCube,
  ``diagonalStepDiagram,
  ``PullbackOfParallelEquivalences,
  ``isPullbackSquare_diagonalStepConePoint,
  ``areHomotopic_towerStep_diagonalStepConePoint,
  ``isNConnective_right_diagonalStepConePoint,
  ``diagonalTowerStepsConnective,
  ``IsInfinityTopos.postnikovTowersConverge_of_covers_of_parallelEquivalences]
