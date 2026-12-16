module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.FilteredHFinal

/-!
Narrow-import witnesses for HTT Remark 5.3.1.17 in its printed form. Run with
`lake env lean -DwarningAsError=true tests/FilteredHFinalImports.lean` after building the Book.

The module alone supplies the predicate of Definition 1.2.12.1, the Book predicate of
Definition 5.3.1.7 and the remark for a final object in the sense of Definition 1.2.12.1. This
file is itself a module, so it sees only what the module exports. The import of
`HigherToposTheory.Chapter2.LocallyCartesianFibrations` supplies only the instance
`quasicategory_stdSimplex`, used for the example `Δ[1]`.
-/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u v

namespace FilteredHFinalImportTests

example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (y : C _⦋0⦌) (hy : SimplicialMap.IsHFinal y) : IsKappaFiltered C κ :=
  isKappaFiltered_of_isHFinal hκ y hy

-- Vertex 1 of the walking arrow is final in that sense, so `Δ[1]` is κ-filtered for every
-- regular κ, in particular filtered.
example {κ : Cardinal.{v}} (hκ : κ.IsRegular) : IsKappaFiltered (Δ[1] : SSet.{u}) κ :=
  isKappaFiltered_of_isHFinal hκ _ isHFinal_stdSimplex_one

example : IsFiltered (Δ[1] : SSet.{u}) :=
  isKappaFiltered_of_isHFinal Cardinal.isRegular_aleph0 _ isHFinal_stdSimplex_one

end FilteredHFinalImportTests

/-! ### Axiom audit -/

-- HTT Remark 5.3.1.17.
#print axioms isKappaFiltered_of_isHFinal
