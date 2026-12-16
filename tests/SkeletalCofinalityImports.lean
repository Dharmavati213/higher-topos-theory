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

example (hF : ∀ n, Mono (F.map (boundary n).ι)) (η : F ⟶ 𝟭 SSet.{u})
    (h : ∀ n : ℕ, IsCofinal (η.app Δ[n])) (K : SSet.{u}) : IsCofinal (η.app K) :=
  isCofinal_app_of_isCofinal_app_stdSimplex hF η h K

example (hF : ∀ n, Mono (F.map (boundary n).ι)) (η : F ⟶ 𝟭 SSet.{u})
    (h : ∀ n : ℕ, IsRightCofinal (η.app Δ[n])) (K : SSet.{u}) : IsRightCofinal (η.app K) :=
  isRightCofinal_app_of_isRightCofinal_app_stdSimplex hF η h K

-- A functor that preserves monomorphisms satisfies the boundary hypothesis.
example [F.PreservesMonomorphisms] (η : F ⟶ 𝟭 SSet.{u})
    (h : ∀ n : ℕ, IsCofinal (η.app Δ[n])) (K : SSet.{u}) : IsCofinal (η.app K) :=
  isCofinal_app_of_isCofinal_app_stdSimplex (fun _ ↦ inferInstance) η h K

end SkeletalCofinalityImportTests
