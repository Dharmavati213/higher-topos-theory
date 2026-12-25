module

import HigherToposTheory

/-! Public import checks for topological localizations (HTT 6.2.1.6). -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.IsKappaAccessibleQuasicategory.exists_small_generators,
   ``HigherToposTheory.IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_isKappaAccessible,
   ``HigherToposTheory.isLeftExact_of_isTopologicalLocalization,
   ``HigherToposTheory.isAccessible_of_isTopologicalLocalization,
   ``HigherToposTheory.isAccessible_and_isLeftExact_of_isTopologicalLocalization,
   ``HigherToposTheory.isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization]
