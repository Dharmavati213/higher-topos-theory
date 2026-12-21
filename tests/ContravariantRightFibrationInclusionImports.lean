module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [ ``contravariantTerminalTriangle_fibration_iff_bifibrant,
    ``rightFibrationSliceHomIso,
    ``exists_contravariantBifibrantReplacement,
    ``contravariantBifibrantToRightFibration_simplex ]
