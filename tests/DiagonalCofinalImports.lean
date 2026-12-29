module
import HigherToposTheory.Chapter5.DiagonalCofinal

/-!
Narrow-import witnesses for HTT Proposition 5.3.1.22.
Run with `lake env lean -DwarningAsError=true tests/DiagonalCofinalImports.lean`
after building the Book.

The module alone supplies the diagonal, its value on vertices, the extension of a
transformation to a constant diagram over the right cone, the resulting criterion, the
converse, the forward direction and the equivalence.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u v

namespace DiagonalCofinalImportTests

example (K C : SSet.{u}) : C ⟶ functorSimplicialSet K C := functorDiagonal K C

-- A constant cylinder on a diagram that is already constant gives the criterion's data.
example {K C : SSet.{u}} (c : C _⦋0⦌) :
    ∃ (c' : C _⦋0⦌) (w : (Δ[1] : SSet.{u}) ⊗ K ⟶ C),
      leftCylinderEndpoint 0 K ≫ w = (SSet.const c : K ⟶ C) ∧
        leftCylinderEndpoint 1 K ≫ w = SSet.const c' :=
  ⟨c, SSet.const c, SSet.comp_const _ _, SSet.comp_const _ _⟩

end DiagonalCofinalImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.functorSimplicialSetVertexEquiv_functorDiagonal,
  ``HigherToposTheory.exists_simplicialRightCone_of_cylinder,
  ``HigherToposTheory.isKappaFiltered_of_exists_cylinder,
  ``HigherToposTheory.isKappaFiltered_of_isCofinal_functorDiagonal,
  ``HigherToposTheory.isCofinal_functorDiagonal_of_isKappaFiltered,
  ``HigherToposTheory.isKappaFiltered_iff_isCofinal_functorDiagonal]

example : List Lean.Name := [
  ``HigherToposTheory.uncurry_functorDiagonal]
