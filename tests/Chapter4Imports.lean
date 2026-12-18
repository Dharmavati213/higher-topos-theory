module

import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter4.FatJoinSimplices
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.IntervalNecklaceReplacement
import HigherToposTheory.Chapter4.NecklaceNormalForm
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-! Public names exposed by the chapter imports. -/

open HigherToposTheory

-- CoherentNerveUnitEquivalenceImports
example : List Lean.Name := [
  ``HigherToposTheory.GeometricFunctorInvariance.isEquivalence_id,
  ``HigherToposTheory.GeometricFunctorInvariance.isEquivalence_of_comp_right,
  ``HigherToposTheory.TopologicalCategory.isGeometricEquivalence_id,
  ``HigherToposTheory.TopologicalCategory.isGeometricEquivalence_of_comp_right,
  ``HigherToposTheory.topologicalCoherentRealizationUnit_isCategoricalEquivalence,
  ``HigherToposTheory.topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence,
  ``HigherToposTheory.SimplicialMap.exists_isCategoricalEquivalence_quasicategory]

-- FatJoinSimplicesImports
example : List Lean.Name := [
  ``HigherToposTheory.fatJoinStdCylinderOrdinal_apply,
  ``HigherToposTheory.fatJoinCylinderComparison_stdSimplex,
  ``HigherToposTheory.fatJoinStdSection_comp,
  ``HigherToposTheory.categoricalEquivalences_fatJoinComparison_stdSimplex,
  ``HigherToposTheory.isCategoricalEquivalence_fatJoinComparison_stdSimplex]

-- InitialObjectDualityImports
example : List Lean.Name := [
  ``HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial,
  ``HigherToposTheory.SimplicialMap.IsHInitial.of_isInitial,
  ``HigherToposTheory.SimplicialMap.isHInitial_iff_isHFinal_op,
  ``HigherToposTheory.SimplicialMap.isHInitial_iff_of_innerAnodyneExtensions,
  ``SimplicialMap.isInitial_of_isHInitial,
  ``isHInitial_iff_weakEquivalence,
  ``SimplicialMap.isHInitial_iff_weakEquivalence,
  ``SimplicialMap.isHFinal_iff_of_innerAnodyneExtensions]

-- IntervalNecklaceReplacementImports
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape',
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape]

-- NecklaceNormalFormImports
example : List Lean.Name := [
  ``HigherToposTheory.NecklaceVertexMap.eq_of_isTotallyNondegenerate,
  ``HigherToposTheory.exists_comp_eq_of_degenerate,
  ``HigherToposTheory.FlaggedOver.exists_isTerminal_flanked,
  ``HigherToposTheory.necklaceStrictFibersContractible,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_rightMappingComparison]

-- RightAnodyneJoinsImports
example : List Lean.Name := [
  ``HigherToposTheory.fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration,
  ``HigherToposTheory.isRightAnodyne_of_isPushout_join_anodyne,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_point,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_of_anodyne_vertex,
  ``HigherToposTheory.isWeaklyContractible_of_anodyne_vertex]

-- RightMappingComparisonConsequencesImports
example : List Lean.Name := [
  ``HigherToposTheory.forall_simplicialGeometricWeakEquivalences_rightMappingComparison,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection,
  ``HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal,
  ``HigherToposTheory.SimplicialMap.isHFinal_of_isFinal,
  ``HigherToposTheory.SimplicialMap.isHInitial_of_isInitial,
  ``HigherToposTheory.SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal',
  ``HigherToposTheory.SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial',
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms,
  ``simplicialGeometricWeakEquivalences_rightMappingComparison,
  ``necklaceStrictFibersContractible]
