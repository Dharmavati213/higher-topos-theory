module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.isCartesianEdge_arrowTarget_iff_isEquivalenceEdge,
    ``HigherToposTheory.isPullbackSquare_iff_isEquivalenceEdge_ι₀,
    ``HigherToposTheory.isPullbackSquare_of_isEquivalenceEdge_ι,
    ``HigherToposTheory.isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero,
    ``HigherToposTheory.isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint,
    ``HigherToposTheory.isPushoutSquare_iff_isPullbackSquare_op,
    ``HigherToposTheory.isPushoutSquare_iff_isEquivalenceEdge_ι₁,
    ``HigherToposTheory.isPushoutSquare_of_isEquivalenceEdge_ι,
    ``HigherToposTheory.isPushoutSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_one,
    ``HigherToposTheory.isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint]
