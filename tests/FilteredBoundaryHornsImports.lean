module

import HigherToposTheory.Chapter5.FilteredBoundaryHorns
import LeanFormalizations.Quasicategories.PosetNerveCones

/-!
Narrow-import witnesses for HTT Lemma 5.3.1.14.
Run with `lake env lean -DwarningAsError=true tests/FilteredBoundaryHornsImports.lean`
after building the Book. The shared poset module is used only to cone off boundary diagrams
in the nerve of a poset with a greatest element. This file is itself a module, so it sees
only what the modules export.
-/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (boundaryToLastHorn posetNerveConeRetraction
  simplicialJoinInl_posetNerveConeRetraction)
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

#print axioms isFiltered_iff_extend_boundaryToLastHorn
#print axioms isFiltered_of_extend_boundaryToLastHorn
#print axioms isFiltered_iff_rightCone_boundary

end FilteredBoundaryHornsImportTests
