import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Order.ULift

/-!
Narrow-import witnesses for the homotopy theorems on nerves of small categories.
Run with `lake env lean -DwarningAsError=true tests/NerveHomotopyTheoremsImports.lean`
after building the Book.

The module alone supplies the simplicial homotopy of a natural transformation, the
adjunction theorem and the dual of Theorem A, here in universe `u` on the inclusion of
the bottom element of `ULift (Fin 3)`.
-/

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

universe u

namespace NerveHomotopyTheoremsImportTests
noncomputable section

/-- The bottom element of `ULift (Fin 3)`, with right adjoint the constant map. -/
theorem gc_bottom : GaloisConnection (fun _ : ULift.{u} (Fin 1) ↦ (⟨0⟩ : ULift.{u} (Fin 3)))
    (fun _ : ULift.{u} (Fin 3) ↦ (⟨0⟩ : ULift.{u} (Fin 1))) := by
  rintro ⟨a⟩ ⟨b⟩
  change (0 : Fin 3) ≤ b ↔ a ≤ 0
  exact iff_of_true (Fin.zero_le b) (le_of_eq (Subsingleton.elim a 0))

/-- The inclusion of the bottom element of `ULift (Fin 3)`. -/
abbrev bottomInclusion : ULift.{u} (Fin 1) ⥤ ULift.{u} (Fin 3) := gc_bottom.monotone_l.functor

/-- The collapse of `ULift (Fin 3)` onto the point. -/
abbrev collapse : ULift.{u} (Fin 3) ⥤ ULift.{u} (Fin 1) := gc_bottom.monotone_u.functor

-- The unit of the adjunction is a natural transformation `𝟭 ⟶ bottomInclusion ⋙ collapse`,
-- which gives a simplicial homotopy of nerves.
example : SSet.Homotopy (nerveMap (𝟭 (ULift.{u} (Fin 1))))
    (nerveMap (bottomInclusion.{u} ⋙ collapse)) :=
  nerveNatTransHomotopy gc_bottom.{u}.adjunction.unit

example : simplicialGeometricWeakEquivalences (nerveMap bottomInclusion.{u}) :=
  simplicialGeometricWeakEquivalences_nerveMap_left_of_adjunction gc_bottom.adjunction

example : simplicialGeometricWeakEquivalences (nerveMap collapse.{u}) :=
  simplicialGeometricWeakEquivalences_nerveMap_right_of_adjunction gc_bottom.adjunction

-- Every `CostructuredArrow bottomInclusion d` has a terminal object, so the dual of
-- Theorem A applies.
example : simplicialGeometricWeakEquivalences (nerveMap bottomInclusion.{u}) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow _
    fun d ↦ isWeaklyContractible_nerve_of_isTerminal
      (mkTerminalOfRightAdjoint _ gc_bottom.adjunction d)

end
end NerveHomotopyTheoremsImportTests
