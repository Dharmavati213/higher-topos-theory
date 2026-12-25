module

import HigherToposTheory

-- CatInfinityColimitTotalSpace (HTT Corollary 3.3.4.3, colimits in Cat∞ as classified total spaces)
example : List Lean.Name :=
  [``HigherToposTheory.innerFibration_of_uliftFunctor_map,
    ``HigherToposTheory.isCartesianFibration_of_uliftFunctor_map,
    ``HigherToposTheory.CartesianFibrationsEquivalent.of_uliftFunctor_map,
    ``HigherToposTheory.exists_small_classifiesCartesianFibration,
    ``HigherToposTheory.MarkedSSet.absoluteCartesianEquivalences_left_of_isCartesianEquivalence,
    ``HigherToposTheory.classifierLeftConeApex,
    ``HigherToposTheory.exists_cospan_classifiedColimitApex,
    ``HigherToposTheory.nonempty_iso_classifiedColimitApex]
