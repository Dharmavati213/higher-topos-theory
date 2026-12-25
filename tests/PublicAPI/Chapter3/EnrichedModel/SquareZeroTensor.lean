module

import HigherToposTheory

open HigherToposTheory.SquareZero

-- The degree-zero functor into the square-zero tensor is strong monoidal
example : List Lean.Name := [
  ``degreeZero,
  ``degreeZeroMonoidal]
