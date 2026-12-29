module

import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint

open HigherToposTheory

example : List Lean.Name := [
  ``relativeNerveFunctor,
  ``RelativeNerve.lastVertex,
  ``RelativeNerve.LeftAdjointSimplex.equiv,
  ``RelativeNerve.LeftAdjointSimplex.equiv_restrict,
  ``RelativeNerve.leftAdjointFunctor,
  ``RelativeNerve.unitMap_projection,
  ``RelativeNerve.counitValue_mk,
  ``RelativeNerve.adjunction]
