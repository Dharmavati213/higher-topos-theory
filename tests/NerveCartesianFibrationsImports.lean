import HigherToposTheory.Chapter2.NerveCartesianFibrations

/-!
Narrow-import regressions for HTT Remark 2.4.2.2, with the Cartesian edges of ordinary nerves.
Run with `lake env lean -DwarningAsError=true tests/NerveCartesianFibrationsImports.lean`
after building the Book.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace NerveCartesianFibrationsImportTests

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

-- Isomorphisms give Cartesian edges, for every functor.
example (F : C ⥤ D) {a b : C} (φ : a ≅ b) :
    IsCartesianEdge (nerveMap F) (yonedaEquiv.symm (ComposableArrows.mk₁ φ.hom)) :=
  (isCartesianEdge_nerveMap_iff_isStronglyCartesian F φ.hom).2 inferInstance

-- A Cartesian edge of a nerve is Cartesian in Mathlib's weaker sense.
example (F : C ⥤ D) {a b : C} (φ : a ⟶ b)
    (h : IsCartesianEdge (nerveMap F) (yonedaEquiv.symm (ComposableArrows.mk₁ φ))) :
    F.IsCartesian (F.map φ) φ :=
  have := (isCartesianEdge_nerveMap_iff_isStronglyCartesian F φ).1 h
  inferInstance

end NerveCartesianFibrationsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.innerFibration_nerveMap,
  ``HigherToposTheory.isCartesianEdge_nerveMap_iff_isStronglyCartesian,
  ``HigherToposTheory.isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom,
  ``HigherToposTheory.isCartesianFibration_nerveMap_iff_isFibered,
  ``HigherToposTheory.isCartesianFibration_nerveMap]
