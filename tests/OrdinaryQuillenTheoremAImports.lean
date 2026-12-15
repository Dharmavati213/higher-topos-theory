import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Order.ULift

/-!
Narrow-import witnesses for HTT Corollary 4.1.3.3.
Run with `lake env lean -DwarningAsError=true tests/OrdinaryQuillenTheoremAImports.lean`
after building the Book.

The chain description of undercategories of nerves takes categories with objects in
`Type v` and morphisms in `Type u`. It applies to the large category `Type u`, whose
nerve lies in universe `u + 1`. Corollary 4.1.3.3 is instantiated in universe `u` on the
inclusion of the top element of `ULift (Fin 3)`.
-/

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

universe u

namespace OrdinaryQuillenTheoremAImportTests
noncomputable section

/-! ### Undercategories of nerves of large categories -/

-- An `n`-simplex of the undercategory of `N(Type u)` at `PUnit` is a chain of `n + 1`
-- functions starting at `PUnit`.
example (n : ℕ) :
    ((Δ[n] : SSet.{u + 1}) ⟶ simplicialUndercategory
      (SSet.const (nerveVertex (PUnit : Type u)) : Δ[0] ⟶ nerve (Type u))) ≃
      { F : ComposableArrows (Type u) (n + 1) // F.obj 0 = PUnit } :=
  nerveUndercategoryHomEquiv _ n

-- The empty type is initial, so the undercategory projection at it is an isomorphism.
example : IsIso (simplicialUndercategoryProjection
    (SSet.const (nerveVertex (PEmpty : Type u)) : Δ[0] ⟶ nerve (Type u))) :=
  isIso_simplicialUndercategoryProjection_nerve_of_isInitial Types.isInitialPEmpty

/-! ### Corollary 4.1.3.3 in universe `u` -/

/-- The top element of `ULift (Fin 3)`, with left adjoint the constant map. -/
theorem gc_top : GaloisConnection (fun _ : ULift.{u} (Fin 3) ↦ (⟨0⟩ : ULift.{u} (Fin 1)))
    (fun _ : ULift.{u} (Fin 1) ↦ (⟨2⟩ : ULift.{u} (Fin 3))) := by
  rintro ⟨a⟩ ⟨b⟩
  change (0 : Fin 1) ≤ b ↔ a ≤ 2
  fin_cases a <;> fin_cases b <;> decide

/-- The inclusion of the top element of `ULift (Fin 3)`, a functor between categories
with objects and morphisms in `Type u`. -/
abbrev topInclusion : ULift.{u} (Fin 1) ⥤ ULift.{u} (Fin 3) := gc_top.monotone_u.functor

theorem isWeaklyContractible_nerve_structuredArrow (d : ULift.{u} (Fin 3)) :
    HigherToposTheory.IsWeaklyContractible (nerve (StructuredArrow d topInclusion.{u})) :=
  isWeaklyContractible_nerve_of_isInitial (mkInitialOfLeftAdjoint _ gc_top.adjunction d)

example : simplicialGeometricWeakEquivalences (nerveMap topInclusion.{u}) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow _
    isWeaklyContractible_nerve_structuredArrow

example : IsCofinal (nerveMap topInclusion.{u}) :=
  (isCofinal_nerveMap_iff _).2 isWeaklyContractible_nerve_structuredArrow

-- The hypothesis of the simplicial form, obtained through the comparison.
example (d : ULift.{u} (Fin 3)) : HigherToposTheory.IsWeaklyContractible
    (pullback (nerveMap topInclusion.{u})
      (simplicialUndercategoryProjection (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve _))) :=
  (isWeaklyContractible_iff_of_iso (nerveStructuredArrowIso _ d)).1
    (isWeaklyContractible_nerve_structuredArrow d)

end
end OrdinaryQuillenTheoremAImportTests
