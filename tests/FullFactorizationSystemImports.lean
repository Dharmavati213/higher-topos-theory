module

import HigherToposTheory.Chapter5.FullFactorizationSystem
import Lean

open HigherToposTheory

example : List Lean.Name :=
  [``factorizationTriangles, ``factorizationLongEdge, ``factorizationTriangleToSquare,
    ``factorizationSquareLeftEdge, ``factorizationTriangleToSquare_comp_leftEdge,
    ``IsFactorizationSystem.categoricalEquivalences_factorizationSquareLeftEdge,
    ``isFactorizationSystem_iff_trivialKanFibrations_factorizationLongEdge]
