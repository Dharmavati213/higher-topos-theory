module

import HigherToposTheory.Chapter4.IdemCofinalApproximation

/-! Narrow import test for `HigherToposTheory.Chapter4.IdemCofinalApproximation`
(HTT Proposition 4.4.5.17 and Remark 4.4.5.18). -/

example : List Lean.Name :=
  [ ``HigherToposTheory.linearOrderToIdem
  , ``HigherToposTheory.linearOrderToIdemMap
  , ``HigherToposTheory.linearOrderToIdemMap_app_nonDegenerate
  , ``HigherToposTheory.linearOrderToIdemMap_nonDegenerate
  , ``HigherToposTheory.existsUnique_nonDegenerate_to_idem
  , ``HigherToposTheory.LinearOrderIdemCommaPoset
  , ``HigherToposTheory.LinearOrderIdemCommaPoset.instPartialOrder
  , ``HigherToposTheory.LinearOrderIdemCommaPoset.le_iff
  , ``HigherToposTheory.LinearOrderIdemCommaPoset.fstFunctor
  , ``HigherToposTheory.isFiltered_nerve_linearOrderIdemCommaPoset
  , ``HigherToposTheory.linearOrderIdemCommaSnd
  , ``HigherToposTheory.linearOrderIdemCommaSnd_projection
  , ``HigherToposTheory.linearOrderIdemCommaComparison
  , ``HigherToposTheory.linearOrderIdemCommaComparison_fst
  , ``HigherToposTheory.linearOrderIdemCommaComparison_snd
  , ``HigherToposTheory.isIso_linearOrderIdemCommaComparison
  , ``HigherToposTheory.isCofinal_linearOrderToIdemMap
  , ``HigherToposTheory.natToIdemMap
  , ``HigherToposTheory.isCofinal_natToIdemMap
  , ``HigherToposTheory.natToIdemMap_comp_app_zero
  , ``HigherToposTheory.natToIdemMap_comp_app_edge
  , ``HigherToposTheory.isCategoricalEquivalence_simplicialUndercategoryRestrict_natToIdemMap
  , ``HigherToposTheory.isInitial_simplicialUndercategoryRestrict_natToIdemMap_iff
  , ``HigherToposTheory.isHInitial_simplicialUndercategoryRestrict_natToIdemMap_iff
  ]
