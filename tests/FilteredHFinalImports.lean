module

import HigherToposTheory.Chapter5.FilteredHFinal

/-!
Import checks for HTT Remark 5.3.1.17 in its printed form.
See `Examples/FilteredHFinal.lean` for witnesses.
-/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u v

namespace FilteredHFinalImportTests

example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (y : C _⦋0⦌) (hy : SimplicialMap.IsHFinal y) : IsKappaFiltered C κ :=
  isKappaFiltered_of_isHFinal hκ y hy

end FilteredHFinalImportTests
