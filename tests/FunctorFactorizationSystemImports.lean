module

import HigherToposTheory
import Lean

open HigherToposTheory

example : List Lean.Name :=
  [``pointwiseEdgeClass, ``pointwiseFactorizationTrianglesIso,
    ``pointwiseFactorizationLongEdge_exchange, ``IsFactorizationSystem.pointwise]
