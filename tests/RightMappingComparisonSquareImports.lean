module
import HigherToposTheory.Chapter4.RightMappingComparisonSquare

/-!
Narrow-import witnesses for the HHR §6.2 square of the printed comparison. Run with
`lake env lean -DwarningAsError=true tests/RightMappingComparisonSquareImports.lean` after
building the Book.

The module alone supplies the change of index category for categories of simplices and its two
strict squares, the two-out-of-three statement for a change of index category, the canonical
cocone of shaped objects with its zigzag, the strict squares for `rightMappingComparison`, the
canonical strict-fibre premise for necklaces, and the conditional theorems with their
consequences. This file is itself a module, so the checks by `rfl` use only what the module
exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (toKanHomotopyCategory IsFinal)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap)
open scoped Simplicial

universe u

namespace RightMappingComparisonSquareImportTests
noncomputable section

/-! ### Exported descriptions -/

section Descriptions

variable {𝒜 ℬ : Type u} [Category.{u} 𝒜] [Category.{u} ℬ] (G : 𝒜 ⥤ ℬ) (D : ℬ ⥤ SSet.{u})
  {Z : SSet.{u}} (ι : D ⟶ (Functor.const ℬ).obj Z)

example : diagramSimplicesReindex G D = Grothendieck.pre (D ⋙ categoryOfSimplicesFunctor) G :=
  rfl

example :
    diagramSimplicesReindex G D ⋙ diagramSimplicesForget D =
      diagramSimplicesForget (G ⋙ D) ⋙ G :=
  rfl

example :
    diagramSimplicesReindex G D ⋙ diagramSimplicesComparison ι =
      diagramSimplicesComparison (Functor.whiskerLeft G ι) :=
  rfl

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) (P : DoublyPointedSSet.{u})

example : shapedOverHom real P = inducedFunctor _ ⋙ Over.forget P ⋙
    DoublyPointedSSet.realizedHomFunctor :=
  rfl

example (x : ShapedOver real P) :
    (shapedOverCocone real P).app x = DoublyPointedSSet.realizedHomFunctor.map x.arrow :=
  rfl

example :
    NecklaceStrictFibersContractible.{u} ↔
      ∀ (P : DoublyPointedSSet.{u}) (r : ℕ)
        (z : (Δ[r] : SSet.{u}) ⟶
          realizedHom coherentRealization coherentRealizationObjectsIso P.src P.tgt),
        IsWeaklyContractible (nerve (ComparisonFiber (shapedOverCocone necklaceShape P) z)) :=
  Iff.rfl

example {S : SSet.{u}} (s t : S _⦋0⦌) :
    necklaceRightForget real S s t ⋙ shapedOverHom real (DoublyPointedSSet.mk S s t) =
      shapedSimplicesHom real (rightMappingSpace s t) :=
  rfl

end Descriptions

/-! ### Exported theorems -/

section Theorems

variable {Shape : Type u} (real : Shape → DoublyPointedSSet.{u}) {S : SSet.{u}} (s t : S _⦋0⦌)

variable (h : NecklaceStrictFibersContractible.{u})

end Theorems

end
end RightMappingComparisonSquareImportTests

example : List Lean.Name := [
  ``HigherToposTheory.shapedSimplicesCocone_comp_rightMappingComparison,
  ``HigherToposTheory.shapedSimplicesLastVertex_comp_rightMappingComparison,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_rightMappingComparison_of_shapedOver,
  ``HigherToposTheory.NecklaceStrictFibersContractible.simplicialGeometricWeakEquivalences_rightMappingComparison,
  ``HigherToposTheory.NecklaceStrictFibersContractible.forall_simplicialGeometricWeakEquivalences_rightMappingComparison,
  ``HigherToposTheory.NecklaceStrictFibersContractible.isHFinal_of_isFinal,
  ``HigherToposTheory.NecklaceStrictFibersContractible.isWeaklyContractible_nerve_shapedOver_rightMappingInterval]
