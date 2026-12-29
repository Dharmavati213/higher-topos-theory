module

import HigherToposTheory.Chapter4.SkeletalCofinality

/-!
Narrow-import witnesses for cofinality of a natural transformation from its values on simplices.
Run with `lake env lean -DwarningAsError=true tests/SkeletalCofinalityImports.lean` after
building the Book.

The module alone supplies the statement for the Book predicate `IsCofinal` and for the shared
predicate `IsRightCofinal`. This file is itself a module, so it sees only what the module
exports.
-/

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsRightCofinal)
open scoped Simplicial

universe u

namespace SkeletalCofinalityImportTests

variable {F : SSet.{u} ⥤ SSet.{u}} [PreservesColimits F]

-- A functor that preserves monomorphisms satisfies the boundary hypothesis.
example [F.PreservesMonomorphisms] (η : F ⟶ 𝟭 SSet.{u})
    (h : ∀ n : ℕ, IsCofinal (η.app Δ[n])) (K : SSet.{u}) : IsCofinal (η.app K) :=
  isCofinal_app_of_isCofinal_app_stdSimplex (fun _ ↦ inferInstance) η h K

end SkeletalCofinalityImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isCofinal_app_of_isCofinal_app_stdSimplex,
  ``HigherToposTheory.isRightCofinal_app_of_isRightCofinal_app_stdSimplex]
