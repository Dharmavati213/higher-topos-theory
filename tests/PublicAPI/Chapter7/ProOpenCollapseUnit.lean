module

import HigherToposTheory

open HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

example : List Lean.Name :=
  [``collapsePrecompositionUnit, ``collapsePrecompositionUnit_isUnit,
    ``collapsePrecompositionUnit_evalSource]
