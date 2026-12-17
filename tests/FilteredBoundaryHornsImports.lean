module

import HigherToposTheory.Chapter5.FilteredBoundaryHorns

/-!
Import checks for HTT Lemma 5.3.1.14.
See `Examples/FilteredTwoElementChain.lean` for witnesses.
-/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (boundaryToLastHorn)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FilteredBoundaryHornsImportTests

example (C : SSet.{u}) [C.Quasicategory] :
    IsFiltered C ↔ ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C),
      ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ C, boundaryToLastHorn n ≫ g = f :=
  isFiltered_iff_extend_boundaryToLastHorn C

example {C : SSet.{u}} [C.Quasicategory]
    (h : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C),
      ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ C, boundaryToLastHorn n ≫ g = f) :
    IsFiltered C :=
  isFiltered_of_extend_boundaryToLastHorn h

end FilteredBoundaryHornsImportTests
