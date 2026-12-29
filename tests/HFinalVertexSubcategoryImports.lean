module

import HigherToposTheory.Chapter4.HFinalVertexSubcategory

/-!
Narrow-import witnesses for HTT Proposition 1.2.12.9 in its printed form. Run with
`lake env lean -DwarningAsError=true tests/HFinalVertexSubcategoryImports.lean` after building
the Book.

The module alone supplies the predicate of Definition 1.2.12.1 on objects of the homotopy
category, its comparison with strong finality in a quasicategory and the dichotomy for both forms
of the full subcategory. This file is itself a module, so it sees only what the module exports.

-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HFinalVertexSubcategoryImportTests

example (C : SSet.{u}) (X : C.HomotopyCategory) :
    hFinal C X ↔ SimplicialMap.IsHFinal (HomotopyCategory.objEquiv X) :=
  Iff.rfl

end HFinalVertexSubcategoryImportTests

example : List Lean.Name := [
  ``HigherToposTheory.hFinal_eq_stronglyFinal,
  ``HigherToposTheory.fullSubcategory_hFinal,
  ``HigherToposTheory.fullSubcategory_hFinal_eq_bot_iff,
  ``HigherToposTheory.fullSubcategory_hFinal_eq_bot_or_contractibleKan,
  ``HigherToposTheory.isEmpty_fullSubcategoryPullback_hFinal_iff,
  ``HigherToposTheory.fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan]
