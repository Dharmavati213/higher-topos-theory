module

import HigherToposTheory.Chapter5.FilteredBoundaryHorns

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (boundaryToLastHorn posetNerveConeRetraction
  simplicialJoinInl_posetNerveConeRetraction)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FilteredBoundaryHornsImportTests

-- Boundary diagrams in the nerve of a two-element chain have right cones.
theorem rightCone_boundary_nerve_fin_two (n : ℕ) (f : (∂Δ[n] : SSet.{0}) ⟶ nerve (Fin 2)) :
    ∃ g : LeanFormalizations.Quasicategories.simplicialJoin (∂Δ[n] : SSet.{0}) Δ[0] ⟶
        nerve (Fin 2),
      LeanFormalizations.Quasicategories.simplicialJoinInl _ Δ[0] ≫ g = f :=
  ⟨LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫
      posetNerveConeRetraction (Fin 2), by
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, simplicialJoinInl_posetNerveConeRetraction, Category.comp_id]⟩

-- Hence the nerve is filtered, from cones on its boundary diagrams alone.
example : IsFiltered (nerve (Fin 2)) :=
  (isFiltered_iff_rightCone_boundary _).2 rightCone_boundary_nerve_fin_two

end FilteredBoundaryHornsImportTests
