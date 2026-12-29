module

import HigherToposTheory.Chapter5.FactorizationSystems

/-!
Import regression test verifying that `HigherToposTheory.Chapter5.FactorizationSystems`
exports all expected public declarations with narrow imports. Run with
`lake env lean -DwarningAsError=true tests/FactorizationSystemsImports.lean` after building the Book.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.edgeSource
  , ``HigherToposTheory.edgeTarget
  , ``HigherToposTheory.edgeToUndercategoryVertex
  , ``HigherToposTheory.overcategoryVertexToEdge
  , ``HigherToposTheory.edgeToOvercategoryVertex
  , ``HigherToposTheory.edgeOp
  , ``HigherToposTheory.IsOrthogonal
  , ``HigherToposTheory.rightOrthogonal
  , ``HigherToposTheory.leftOrthogonal
  , ``HigherToposTheory.isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop
  , ``HigherToposTheory.isOrthogonal_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop
  , ``HigherToposTheory.isOrthogonal_iff_of_iso
  , ``HigherToposTheory.isOrthogonal_op_iff
  , ``HigherToposTheory.mem_rightOrthogonal_op_iff
  , ``HigherToposTheory.mem_leftOrthogonal_op_iff
  , ``HigherToposTheory.nerveEdge
  , ``HigherToposTheory.hasLiftingProperty_of_isOrthogonal_nerve
  , ``HigherToposTheory.mem_rlp_of_mem_rightOrthogonal_nerve
  , ``HigherToposTheory.mem_llp_of_mem_leftOrthogonal_nerve
  , ``HigherToposTheory.IsEquivalenceEdge
  , ``HigherToposTheory.isEquivalenceEdge_iff_of_iso
  , ``HigherToposTheory.isEquivalenceEdge_op_iff
  , ``HigherToposTheory.isEquivalenceEdge_iff_forall_trivialKanFibrations_cartesianEdgeFiberSquareTop
  , ``HigherToposTheory.isOrthogonal_of_isEquivalenceEdge_right
  , ``HigherToposTheory.isOrthogonal_of_isEquivalenceEdge_left
  , ``HigherToposTheory.mem_rightOrthogonal_of_isEquivalenceEdge
  , ``HigherToposTheory.mem_leftOrthogonal_of_isEquivalenceEdge
  , ``HigherToposTheory.isOrthogonal_triangle_right_iff
  , ``HigherToposTheory.isOrthogonal_triangle_left_iff
  , ``HigherToposTheory.mem_rightOrthogonal_triangle_iff
  , ``HigherToposTheory.mem_rightOrthogonal_comp
  , ``HigherToposTheory.mem_leftOrthogonal_triangle_iff
  , ``HigherToposTheory.mem_leftOrthogonal_comp
  , ``HigherToposTheory.arrowVertex
  , ``HigherToposTheory.edgeOfArrowVertex
  , ``HigherToposTheory.edgeOfArrowVertex_arrowVertex
  , ``HigherToposTheory.arrowVertex_edgeOfArrowVertex
  , ``HigherToposTheory.IsEdgeRetract
  , ``HigherToposTheory.isEdgeRetract_op_iff
  , ``HigherToposTheory.isOrthogonal_of_isEdgeRetract_right
  , ``HigherToposTheory.isOrthogonal_of_isEdgeRetract_left
  , ``HigherToposTheory.mem_rightOrthogonal_of_isEdgeRetract
  , ``HigherToposTheory.mem_leftOrthogonal_of_isEdgeRetract
  , ``HigherToposTheory.isOrthogonal_of_isPullback_right
  , ``HigherToposTheory.mem_rightOrthogonal_of_isPullback
  , ``HigherToposTheory.arrowCoherentPushoutSquare
  , ``HigherToposTheory.isOrthogonal_of_isPushout_left
  , ``HigherToposTheory.mem_leftOrthogonal_of_isPushout
  , ``HigherToposTheory.isOrthogonal_of_isLimitDiagram_right
  , ``HigherToposTheory.mem_rightOrthogonal_of_isLimitDiagram
  , ``HigherToposTheory.isOrthogonal_of_isColimitDiagram_left
  , ``HigherToposTheory.mem_leftOrthogonal_of_isColimitDiagram
  , ``HigherToposTheory.IsFactorizationSystem
  , ``HigherToposTheory.trivialFactorizationSystem
  , ``HigherToposTheory.IsFactorizationSystem.op
  , ``HigherToposTheory.IsFactorizationSystem.left_eq_leftOrthogonal
  , ``HigherToposTheory.IsFactorizationSystem.right_eq_rightOrthogonal
  , ``HigherToposTheory.IsFactorizationSystem.ext_left
  , ``HigherToposTheory.IsFactorizationSystem.ext_right
  , ``HigherToposTheory.IsFactorizationSystem.left_of_isEquivalenceEdge
  , ``HigherToposTheory.IsFactorizationSystem.right_of_isEquivalenceEdge
  , ``HigherToposTheory.IsFactorizationSystem.left_comp
  , ``HigherToposTheory.IsFactorizationSystem.right_comp
  , ``HigherToposTheory.IsFactorizationSystem.leftMorphismProperty
  , ``HigherToposTheory.IsFactorizationSystem.rightMorphismProperty
  , ``HigherToposTheory.IsFactorizationSystem.leftSubcategory
  , ``HigherToposTheory.IsFactorizationSystem.rightSubcategory
  , ``HigherToposTheory.IsFactorizationSystem.quasicategory_leftSubcategory
  , ``HigherToposTheory.IsFactorizationSystem.quasicategory_rightSubcategory
  , ``HigherToposTheory.IsFactorizationSystem.mem_leftSubcategory_vertex
  , ``HigherToposTheory.IsFactorizationSystem.mem_rightSubcategory_vertex
  , ``HigherToposTheory.IsFactorizationSystem.mem_leftSubcategory_edge_iff
  , ``HigherToposTheory.IsFactorizationSystem.mem_rightSubcategory_edge_iff
  , ``HigherToposTheory.IsCocartesianFibration.factorizationSystem
  , ``HigherToposTheory.IsCocartesianFibration.right_eq_univ_of_isCategoricalEquivalence_toPt
  , ``HigherToposTheory.IsCocartesianFibration.left_eq_equivalences_of_isCategoricalEquivalence_toPt
  , ``HigherToposTheory.IsCocartesianFibration.left_eq_univ_of_isIso
  , ``HigherToposTheory.IsCocartesianFibration.right_eq_equivalences_of_isIso
  ]
