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

example (K C : SSet.{u}) : uncurry (functorDiagonal K C) =
    CartesianMonoidalCategory.snd K C :=
  uncurry_functorDiagonal K C

example (K C : SSet.{u}) (c : C _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C ((functorDiagonal K C).app (op ⦋0⦌) c) =
      SSet.const c :=
  functorSimplicialSetVertexEquiv_functorDiagonal K C c

example {K Q : SSet.{u}} [Q.Quasicategory] (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (q : Q _⦋0⦌)
    (h₁ : leftCylinderEndpoint 1 K ≫ h = SSet.const q) :
    ∃ g : simplicialRightCone K ⟶ Q,
      simplicialRightConeDiagram.app K ≫ g = leftCylinderEndpoint 0 K ≫ h :=
  exists_simplicialRightCone_of_cylinder h q h₁

example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (h : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → IsCofinal (functorDiagonal K C)) :
    IsKappaFiltered C κ :=
  isKappaFiltered_of_isCofinal_functorDiagonal hκ h

-- A constant cylinder on a diagram that is already constant gives the criterion's data.
example {K C : SSet.{u}} (c : C _⦋0⦌) :
    ∃ (c' : C _⦋0⦌) (w : (Δ[1] : SSet.{u}) ⊗ K ⟶ C),
      leftCylinderEndpoint 0 K ≫ w = (SSet.const c : K ⟶ C) ∧
        leftCylinderEndpoint 1 K ≫ w = SSet.const c' :=
  ⟨c, SSet.const c, SSet.comp_const _ _, SSet.comp_const _ _⟩

example {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ) {K : SSet.{u}}
    (hK : HasCardinalLT K.N κ) : IsCofinal (functorDiagonal K C) :=
  isCofinal_functorDiagonal_of_isKappaFiltered hC hK

example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered C κ ↔
      ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → IsCofinal (functorDiagonal K C) :=
  isKappaFiltered_iff_isCofinal_functorDiagonal hκ

end DiagonalCofinalImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.functorSimplicialSetVertexEquiv_functorDiagonal,
  ``HigherToposTheory.exists_simplicialRightCone_of_cylinder,
  ``HigherToposTheory.isKappaFiltered_of_exists_cylinder,
  ``HigherToposTheory.isKappaFiltered_of_isCofinal_functorDiagonal]
#print axioms HigherToposTheory.isCofinal_functorDiagonal_of_isKappaFiltered
#print axioms HigherToposTheory.isKappaFiltered_iff_isCofinal_functorDiagonal
