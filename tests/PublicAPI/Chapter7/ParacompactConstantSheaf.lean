module

import HigherToposTheory

-- HTT Theorem 7.1.0.1 for paracompact spaces
example : List Lean.Name := [
  ``HigherToposTheory.paracompact_constantSheaf_equiv,
  ``HigherToposTheory.paracompact_constantSheaf_bijection,
  ``HigherToposTheory.ContinuousMapHomotopyClasses,
  ``HigherToposTheory.projectionToPoint,
  ``HigherToposTheory.constantSheafPullback,
  ``HigherToposTheory.isQuasicategoryLeftAdjoint_constantSheafPullback,
  ``HigherToposTheory.pointSheafFunctor,
  ``HigherToposTheory.sheafValue_pointSheafFunctor_top]
