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

-- The first assertion of the remark: the nerve of any functor is an inner fibration.
example (F : C ⥤ D) : InnerFibration (nerveMap F) :=
  innerFibration_nerveMap F

-- The edge of `N(C)` given by `φ` is Cartesian exactly when `φ` is strongly Cartesian.
example (F : C ⥤ D) {a b : C} (φ : a ⟶ b) :
    IsCartesianEdge (nerveMap F) (yonedaEquiv.symm (ComposableArrows.mk₁ φ)) ↔
      F.IsStronglyCartesian (F.map φ) φ :=
  isCartesianEdge_nerveMap_iff_isStronglyCartesian F φ

-- The same for an arbitrary edge.
example (F : C ⥤ D) (e : (Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    IsCartesianEdge (nerveMap F) e ↔
      F.IsStronglyCartesian (F.map (yonedaEquiv e).hom) (yonedaEquiv e).hom :=
  isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom F e

-- The second assertion of the remark, with Mathlib's Grothendieck fibrations.
example (F : C ⥤ D) : IsCartesianFibration (nerveMap F) ↔ F.IsFibered :=
  isCartesianFibration_nerveMap_iff_isFibered F

example (F : C ⥤ D) [F.IsFibered] : IsCartesianFibration (nerveMap F) :=
  isCartesianFibration_nerveMap F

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
