module

import HigherToposTheory.Chapter4.InfinityColimitComparison

/-!
Narrow-import witnesses for HTT Definition 1.2.13.4, Remarks 1.2.13.5 and 1.2.13.7 and
Proposition 1.2.13.8 for colimits in the printed sense. Run with
`lake env lean -DwarningAsError=true tests/InfinityColimitComparisonImports.lean` after building
the Book.

The module alone supplies the Book colimits and limits, the predicates of Definition 1.2.12.1 and
its dual, the comparisons for a quasicategory and the restated results. This file is itself a
module, so it sees only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace InfinityColimitComparisonImportTests

/-! ### Definition 1.2.13.4 -/

/-! ### Remark 1.2.13.5 -/

example (X : SSet.{u}) (x : X.HomotopyCategory) :
    hInitial X x ↔ SimplicialMap.IsHInitial (HomotopyCategory.objEquiv x) :=
  Iff.rfl

/-! ### Remark 1.2.13.7 -/

/-! ### Proposition 1.2.13.8 -/

end InfinityColimitComparisonImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``IsInfinityColimit.isHInitial,
  ``IsInfinityLimit.isHFinal]

example : List Lean.Name := [
  ``HigherToposTheory.isInfinityColimit_iff_isHInitial,
  ``HigherToposTheory.isInfinityLimit_iff_isHFinal,
  ``HigherToposTheory.IsInfinityColimit.isHInitial,
  ``HigherToposTheory.IsInfinityLimit.isHFinal,
  ``HigherToposTheory.isColimitDiagram_iff_isHInitial,
  ``HigherToposTheory.isLimitDiagram_iff_isHFinal,
  ``HigherToposTheory.hInitial_simplicialUndercategory,
  ``HigherToposTheory.fullSubcategory_hInitial_simplicialUndercategory_eq_bot_iff,
  ``HigherToposTheory.fullSubcategory_hInitial_simplicialUndercategory_eq_bot_or_contractibleKan,
  ``HigherToposTheory.fullSubcategoryPullback_hInitial_simplicialUndercategory_isEmpty_or_contractibleKan,
  ``HigherToposTheory.isHInitial_of_fullSubcategory,
  ``HigherToposTheory.exists_isHInitial_of_fullSubcategory,
  ``HigherToposTheory.exists_isHInitial_of_exists_isHInitial_postcomp,
  ``HigherToposTheory.isHInitial_iff_isHInitial_postcomp,
  ``HigherToposTheory.isHInitial_iff_isHInitial_comp_projection]
