import HigherToposTheory

/-! Public declarations used by the mathematical examples. -/

open CategoryTheory HigherToposTheory SSet

-- LeftMappingSpaceFullFaithfulness
example : List Lean.Name := [
  ``leftMappingSpacePostcomp_eq_leftMappingSpaceMap,
  ``SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp]

-- CartesianFiberSequences
example : List Lean.Name := [
  ``trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne,
  ``isHomotopyCartesian_locallyCartesianFiberSequence]

-- CartesianFibrations
example : List Lean.Name := [
  ``isCartesianEdge_comp,
  ``isCartesianEdge_of_isCartesianEdge_comp,
  ``isCartesianFibration_iff_shared,
  ``IsCartesianFibration.innerFibration,
  ``isCartesianFibration_tfae]

-- CartesianPrismExtension
example : List Lean.Name := [
  ``HigherToposTheory.exists_lift_lastHornBoundaryPrism,
  ``HigherToposTheory.lastHornBoundaryPrism,
  ``HigherToposTheory.lastHornBoundaryPrismEdge,
  ``HigherToposTheory.lastHornPrismEdge,
  ``HigherToposTheory.MarkedSSet.lastHornPrismMarked,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_lastHornPrismMarked,
  ``HigherToposTheory.LastHornPrism.innerStage_eq_collapseHorn]

-- CategoricalEquivalenceClosure
example : List Lean.Name := [
  ``HigherToposTheory.le_of_hom_homotopyCategory_stdSimplex,
  ``HigherToposTheory.SimplicialMap.not_isCategoricalEquivalence_stdSimplex_δ_one,
  ``HigherToposTheory.SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint]

-- CategoricalIntervals
example : List Lean.Name := [
  ``HigherToposTheory.isCategoricalInterval_rightMappingWeight,
  ``HigherToposTheory.IsCategoricalInterval.iff_of_innerAnodyneExtensions,
  ``HigherToposTheory.IsCategoricalInterval.mk',
  ``HigherToposTheory.IsCategoricalInterval.mk_of_isWeaklyContractible,
  ``HigherToposTheory.IsCategoricalInterval.iff_of_quasicategory,
  ``HigherToposTheory.IsCategoricalInterval.isWeaklyContractible_nerve_categoryOfSimplices,
  ``HigherToposTheory.IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex,
  ``HigherToposTheory.isCategoricalInterval_stdSimplex,
  ``HigherToposTheory.isWeaklyContractible_realizedHom_stdSimplex,
  ``HigherToposTheory.rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences,
  ``HigherToposTheory.innerAnodyneExtensions_rightMappingWeightEdge,
  ``HigherToposTheory.rightMappingWeightEdge_app_zero,
  ``HigherToposTheory.rightMappingWeightEdge_app_one]

-- Cofinality
example : List Lean.Name := [
  ``HigherToposTheory.isCofinal_iff_isRightCofinal,
  ``HigherToposTheory.kanComplex_sectionSpace_of_isRightFibration,
  ``HigherToposTheory.exists_isCofinal_comp_not_isCofinal,
  ``HigherToposTheory.isCofinal_and_isRightFibration_iff_trivialKanFibrations,
  ``HigherToposTheory.isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations,
  ``HigherToposTheory.isSmooth_iff_smoothMaps]

-- CofinalUndercategories
example : List Lean.Name := [
  ``HigherToposTheory.IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict,
  ``HigherToposTheory.IsCofinal.isCategoricalEquivalence_simplicialUndercategoryRestrict]

-- Filtered
example : List Lean.Name := [
  ``HigherToposTheory.isKappaFiltered_of_isFinal,
  ``HigherToposTheory.isKappaFiltered_of_isHFinal]

-- HFinalContractibility
example : List Lean.Name := [
  ``simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff,
  ``SimplicialMap.isHFinal_of_isFinal_of_fiberToStraightening]

-- HFinalVertexSubcategory
example : List Lean.Name := [
  ``HigherToposTheory.hFinal_eq_stronglyFinal,
  ``HigherToposTheory.fullSubcategory_hFinal,
  ``HigherToposTheory.fullSubcategory_hFinal_eq_bot_iff,
  ``HigherToposTheory.fullSubcategory_hFinal_eq_bot_or_contractibleKan,
  ``HigherToposTheory.isEmpty_fullSubcategoryPullback_hFinal_iff,
  ``HigherToposTheory.fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan]

-- HomotopyCartesianSquares
example : List Lean.Name := [
  ``isHomotopyCartesian_iff_forall,
  ``isHomotopyCartesian_iff_of_kanCospan,
  ``isHomotopyCartesian_flip_iff]

-- IntervalMappingSpaces
example : List Lean.Name := [
  ``HigherToposTheory.eq_of_isPushout_of_notMem_range,
  ``HigherToposTheory.isPushout_rightMappingIntervalCollapse,
  ``HigherToposTheory.rightMappingIntervalCollapse_eq_coneLeg,
  ``HigherToposTheory.exists_eq_stdSimplex_map_comp_rightMappingIntervalCollapse,
  ``HigherToposTheory.eq_of_tensorHomOf_comp_rightMappingIntervalCollapse,
  ``HigherToposTheory.rightMappingIntervalMap_bijective,
  ``HigherToposTheory.rightMappingIntervalEquiv,
  ``HigherToposTheory.rightMappingIntervalEquiv_symm_rightMappingIntervalMap,
  ``HigherToposTheory.isIso_rightMappingIntervalSimplex,
  ``HigherToposTheory.rightMappingIntervalSpaceIso,
  ``HigherToposTheory.rightMappingIntervalSpaceIso_hom_naturality,
  ``HigherToposTheory.isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval,
  ``HigherToposTheory.intervalShapeToSimplex,
  ``HigherToposTheory.intervalShapeEquivalence,
  ``HigherToposTheory.isWeaklyContractible_nerve_shapedOver_intervalShape_of_rlp,
  ``HigherToposTheory.IsCategoricalInterval.isWeaklyContractible_nerve_shapedOver_intervalShape]

-- LocallyCartesianConsequences
example : List Lean.Name := [
  ``IsCartesianEdge.exists_triangle,
  ``IsLocallyCartesianEdge.exists_triangle,
  ``baseChangeMap_fst,
  ``baseChangeMap_snd,
  ``isPullback_baseChangeMap,
  ``isLocallyCartesianEdge_baseChangeMap_iff,
  ``isLocallyCartesianEdge_first_iff_long_of_fiberwise,
  ``isLocallyCartesianFibration_of_fiberwise,
  ``isCartesianEdge_of_isLocallyCartesianEdge_of_triangle]

-- LocallyCartesianFibrations
example : List Lean.Name := [
  ``quasicategory_stdSimplex,
  ``isCartesianEdge_of_forall_lastOuterHorn_factor,
  ``isCartesianEdge_of_forall_stdSimplex,
  ``isCartesianEdge_of_isLocallyCartesianEdge_of_factor,
  ``isCartesianEdge_of_isLocallyCartesianEdge_of_quasicategory,
  ``IsCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge,
  ``IsCartesianFibration.isLocallyCartesianEdge_iff,
  ``isLocallyCartesianEdge_const,
  ``IsCartesianFibration.isCartesianEdge_const,
  ``IsCartesianFibration.isCartesianEdge_first_iff_long,
  ``stdSimplex_edge_eq_mkOfLe,
  ``stdSimplex_edge_eq_of_apply_eq,
  ``stdSimplex_two_edge_cases,
  ``stdSimplex_one_edge_cases,
  ``IsCartesianFibration.isCartesianEdge_comp_of_apply_eq,
  ``mem_cartesianEdgeSubcomplex_iff,
  ``IsCartesianFibration.mem_cartesianEdgeSubcomplex_iff,
  ``isCartesianEdge_comp_cartesianEdgeSubcomplex_ι,
  ``range_le_cartesianEdgeSubcomplex,
  ``IsCartesianFibration.isCartesianEdge_cartesianEdgeSubcomplex,
  ``IsCartesianFibration.innerFibration_cartesianEdgeSubcomplex,
  ``IsCartesianFibration.isRightFibration_cartesianEdgeSubcomplex,
  ``IsCartesianFibration.isLocallyCartesianFibration,
  ``isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id,
  ``isLocallyCartesianEdge_iff_isCartesianEdge_pullback,
  ``IsCartesianEdge.isLocallyCartesianEdge_first_iff_long,
  ``isLocallyCartesianEdge_long_of_first_of_forall_iff,
  ``isLocallyCartesianEdge_of_forall_long_of_first,
  ``IsCartesianFibration.isCartesianEdge_of_forall_long_of_first,
  ``subsingleton_simplicialOvercategoryFiber_stdSimplex,
  ``le_of_simplicialOvercategoryFiber_stdSimplex,
  ``nonempty_simplicialOvercategoryFiber_stdSimplex,
  ``simplicialOvercategoryFiberHomEquiv_change_id,
  ``isPullback_simplicialOvercategoryFiberChange,
  ``simplicialOvercategoryFiberHomEquiv_restrict_self,
  ``cartesianEdgeFiberSquareTop_comp_simplicialOvercategoryFiberChange,
  ``trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isPullback,
  ``trivialKanFibrations_cartesianEdgeFiberSquareTop_iff,
  ``trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne,
  ``isCartesianEdge_of_forall_long_of_first_stdSimplex,
  ``IsLocallyCartesianFibration.of_isPullback,
  ``forall_long_of_first_of_isPullback,
  ``IsLocallyCartesianFibration.isCartesianEdge_of_forall_long_of_first,
  ``IsLocallyCartesianFibration.isCartesianEdge_tfae,
  ``IsLocallyCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge_of_forall_long,
  ``IsLocallyCartesianFibration.isCartesianFibration_tfae]

-- MarkedPrismGenerators
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.markedPrismInclusions_le_markedAnodyne]

-- NecklaceColimit
open HigherToposTheory.NecklaceShape in
example : List Lean.Name := [
  ``isIso_of_bijective_obj,
  ``ShapedOver.isTerminalMkOfMono,
  ``coherentToNecklaceHomCategory_comp_necklaceHomCategoryToCoherent,
  ``necklaceHomCategoryIso,
  ``isIso_necklaceHomToRealized]

-- NecklaceReplacement
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape',
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape]

-- QuillenTheoremA
example : List Lean.Name := [
  ``HigherToposTheory.isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
  ``HigherToposTheory.isWeaklyContractible_iff_shared,
  ``HigherToposTheory.isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences,
  ``HigherToposTheory.isWeaklyContractible_iff_of_iso,
  ``HigherToposTheory.isCofinal_iff_isWeaklyContractible_pullback,
  ``HigherToposTheory.isLeftCofinal_iff_isWeaklyContractible_pullback,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_isRightAnodyne,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_isCofinal,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible]

-- RightAnodyneJoins
example : List Lean.Name := [
  ``HigherToposTheory.fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration,
  ``HigherToposTheory.isRightAnodyne_of_isPushout_join_anodyne,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_point,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_of_anodyne_vertex,
  ``HigherToposTheory.isWeaklyContractible_of_anodyne_vertex]

-- RightMappingComparison
open LeanFormalizations LeanFormalizations.Quasicategories.RightMappingComparison in
example : List Lean.Name := [
  ``rightMappingSpaceHomEquiv_naturality,
  ``rightMappingSpaceMap_homEquiv,
  ``rightMappingSpaceIso_probe,
  ``rightMappingSpaceIso_naturality]

-- CoherentRealizationComponents
example : List Lean.Name := [
  ``HigherToposTheory.componentCoforkIsColimit,
  ``HigherToposTheory.coherentRealizationComponentsIso,
  ``HigherToposTheory.coherentRealization_isEssentiallySurjective_iff]

-- CoherentRealizationHoms
example : List Lean.Name := [
  ``HigherToposTheory.SimplicialMap.isFullyFaithful_iff,
  ``HigherToposTheory.localizedCoherentHomEquiv_naturality,
  ``HigherToposTheory.SimplicialMap.IsFullyFaithful.isEquivalence_iff]

-- DiagramDecompositionRetraction
example : List Lean.Name := [
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.KF,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfEvaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfIncludePrefix_evaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfIncludeBookSuffix_evaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.fromBook_toBook,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.toBook_fromBook]

-- FinalVertexSubcategory
example : List Lean.Name := [
  ``HigherToposTheory.stronglyFinal_iff_isFinal,
  ``HigherToposTheory.fullSubcategory_stronglyFinal,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_eq_bot_iff,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_contractibleKan,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_eq_bot_or_contractibleKan,
  ``HigherToposTheory.isEmpty_fullSubcategoryPullback_stronglyFinal_iff,
  ``HigherToposTheory.fullSubcategoryPullback_stronglyFinal_contractibleKan,
  ``HigherToposTheory.fullSubcategoryPullback_stronglyFinal_isEmpty_or_contractibleKan]

-- FullSubcategory
example : List Lean.Name := [
  ``HigherToposTheory.mem_fullSubcategory_obj_zero,
  ``HigherToposTheory.fullSubcategoryPullbackIso,
  ``HigherToposTheory.fullSubcategoryPullbackIso_hom_fst,
  ``HigherToposTheory.quasicategoryFullSubcategoryPullbackIso]

-- GeometricHomotopyEnrichment
example : List Lean.Name := [
  ``HigherToposTheory.cgTensor_components_bijective,
  ``HigherToposTheory.cgTensor_homotopyGroup_bijective,
  ``HigherToposTheory.cgWeakEquivalences_tensor,
  ``HigherToposTheory.isIso_geometricHomotopyFunctor_map]

-- GeometricHomotopyPoints
example : List Lean.Name := [
  ``HigherToposTheory.localizedPoint_eq_iff,
  ``HigherToposTheory.localizedPointEquiv,
  ``HigherToposTheory.localizedPointEquiv_naturality,
  ``HigherToposTheory.geometricUnitHomEquiv_apply]

-- MonotoneCoupling
example : List Lean.Name := [
  ``HigherToposTheory.MonotoneCoupling.rectangle_eq_min,
  ``HigherToposTheory.MonotoneCoupling.eq_coupling,
  ``HigherToposTheory.MonotoneCoupling.existsUnique_coupling]

-- RealizationProductProbes
example : List Lean.Name := [
  ``HigherToposTheory.isIso_prodComparison_stdSimplex_left,
  ``HigherToposTheory.bijective_prodComparison_probe,
  ``HigherToposTheory.existsUnique_realizationProduct_probe]

-- RealizedStandardProducts
example : List Lean.Name := [
  ``HigherToposTheory.compactSpace_realization,
  ``HigherToposTheory.isIso_prodComparison_stdSimplex,
  ``HigherToposTheory.realizedStandardProductHomeo_apply]

-- SimplicialGeometricComponents
example : List Lean.Name := [
  ``HigherToposTheory.realizationComponentEquiv,
  ``HigherToposTheory.SimplicialFunctor.isFullyFaithful_iff,
  ``HigherToposTheory.SimplicialFunctor.IsFullyFaithful.bijective_mapπ₀]

-- SimplicialGeometricEnrichment
example : List Lean.Name := [
  ``HigherToposTheory.realizedTensor_homotopyGroup_bijective,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_tensor,
  ``HigherToposTheory.SimplicialFunctor.isFullyFaithful_iff_geometric]

-- SimplicialLocalizedVertices
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_stdSimplex,
  ``HigherToposTheory.localizedSimplexEquiv,
  ``HigherToposTheory.localizedSimplexEquiv_map]

-- SimplicialOrdinaryAction
example : List Lean.Name := [
  ``HigherToposTheory.localizedSimplexProduct_apply,
  ``HigherToposTheory.SimplicialFunctor.localizedHomEquiv_comp,
  ``HigherToposTheory.SimplicialFunctor.isEssentiallySurjective_iff,
  ``HigherToposTheory.SimplicialFunctor.IsFullyFaithful.isEquivalence_iff]

-- StrongFinality
example : List Lean.Name := [
  ``HigherToposTheory.trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace,
  ``HigherToposTheory.isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection]

-- TopologicalEquivalenceCriterion
example : List Lean.Name := [
  ``HigherToposTheory.TopologicalCategory.isGeometricEquivalence_iff,
  ``HigherToposTheory.TopologicalCategory.pathComponentFunctor_geometric_map]
