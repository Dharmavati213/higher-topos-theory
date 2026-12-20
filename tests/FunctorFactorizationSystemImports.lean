module

import HigherToposTheory
import Lean

open HigherToposTheory

example : List Lean.Name :=
  [``pointwiseEdgeClass, ``pointwiseFactorizationTrianglesIso,
    ``pointwiseFactorizationLongEdge_exchange, ``IsFactorizationSystem.pointwise,
    ``uliftStdMapEquiv, ``uliftStdMapEquiv_apply, ``uliftEdgeClass, ``IsFactorizationSystem.ulift,
    ``splitPointwiseEdgeClass, ``IsFactorizationSystem.pointwise_in_ambient]
