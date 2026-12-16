module

import HigherToposTheory.Chapter4.HFinalVertexSubcategory

/-!
Narrow-import witnesses for HTT Proposition 1.2.12.9 in its printed form. Run with
`lake env lean -DwarningAsError=true tests/HFinalVertexSubcategoryImports.lean` after building
the Book.

The module alone supplies the predicate of Definition 1.2.12.1 on objects of the homotopy
category, its comparison with strong finality in a quasicategory and the dichotomy for both forms
of the full subcategory. This file is itself a module, so it sees only what the module exports.
The axiom audit lists each theorem credited in the ledger by this unit.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HFinalVertexSubcategoryImportTests

example (C : SSet.{u}) (X : C.HomotopyCategory) :
    hFinal C X ↔ SimplicialMap.IsHFinal (HomotopyCategory.objEquiv X) :=
  Iff.rfl

example (C : SSet.{u}) [C.Quasicategory] : hFinal C = stronglyFinal C :=
  hFinal_eq_stronglyFinal C

example (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (hFinal C) = LeanFormalizations.Quasicategories.finalVertices C :=
  fullSubcategory_hFinal C

example (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (hFinal C) = ⊥ ↔ ¬ ∃ X : C.HomotopyCategory, hFinal C X :=
  fullSubcategory_hFinal_eq_bot_iff C

example (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (hFinal C) = ⊥ ∨
      (KanComplex (fullSubcategory C (hFinal C) : SSet.{u}) ∧
        trivialKanFibrations (terminal.from (fullSubcategory C (hFinal C) : SSet.{u}))) :=
  fullSubcategory_hFinal_eq_bot_or_contractibleKan C

example (C : SSet.{u}) [C.Quasicategory] :
    IsEmpty ((fullSubcategoryPullback C (hFinal C)) _⦋0⦌) ↔
      ¬ ∃ X : C.HomotopyCategory, hFinal C X :=
  isEmpty_fullSubcategoryPullback_hFinal_iff C

example (C : SSet.{u}) [C.Quasicategory] :
    IsEmpty ((fullSubcategoryPullback C (hFinal C)) _⦋0⦌) ∨
      (KanComplex (fullSubcategoryPullback C (hFinal C)) ∧
        trivialKanFibrations (terminal.from (fullSubcategoryPullback C (hFinal C)))) :=
  fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan C

end HFinalVertexSubcategoryImportTests

/-! ### Axiom audit -/

-- HTT Proposition 1.2.12.9.
#print axioms hFinal_eq_stronglyFinal
#print axioms fullSubcategory_hFinal
#print axioms fullSubcategory_hFinal_eq_bot_iff
#print axioms fullSubcategory_hFinal_eq_bot_or_contractibleKan
#print axioms isEmpty_fullSubcategoryPullback_hFinal_iff
#print axioms fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan
