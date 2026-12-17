module

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
Narrow-import witnesses for `HigherToposTheory.Chapter4.CategoricalEquivalenceConverse`. Run with
`lake env lean -DwarningAsError=true tests/CategoricalEquivalenceConverseImports.lean` after
building the Book.

The module alone supplies the isofibration criterion, the comparison of full faithfulness in the
sense of HTT Definition 1.2.10.1 with homotopy inverses on Book and shared right mapping spaces,
and the conditional and unconditional forms of HTT Proposition 2.2.5.8. This file is itself a module, so it sees only what the
module exports; in particular the definition of `IsofibrationKernel` unfolds here.
-/

open CategoryTheory MorphismProperty SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace CategoricalEquivalenceConverseImportTests
noncomputable section

example : IsofibrationKernel.{u} ↔ ∀ ⦃X Y : SSet.{u}⦄ [Y.Quasicategory] (p : X ⟶ Y),
    quasicategoryIsofibrations p → (mapHomotopyCategory p).EssSurj →
    (∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)) →
    (monomorphisms SSet.{u}).rlp p :=
  Iff.rfl

example (h : ∀ ⦃X Y : SSet.{u}⦄ [Y.Quasicategory] (p : X ⟶ Y), quasicategoryIsofibrations p →
      (mapHomotopyCategory p).EssSurj →
      (∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)) →
      categoricalEquivalences p) :
    IsofibrationKernel.{u} :=
  IsofibrationKernel.of_categoricalEquivalences h

example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) :
    SimplicialMap.IsFullyFaithful p ↔
      ∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse (rightMappingSpaceMap p x y) :=
  SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap p

example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) :
    SimplicialMap.IsFullyFaithful p ↔ ∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y) :=
  SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap p

example (hK : IsofibrationKernel.{u}) {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SimplicialMap.IsCategoricalEquivalence f) : categoricalEquivalences f :=
  hK.categoricalEquivalences_of_isCategoricalEquivalence f hf

example (hK : IsofibrationKernel.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    SimplicialMap.IsCategoricalEquivalence f ↔ categoricalEquivalences f :=
  hK.isCategoricalEquivalence_iff_categoricalEquivalences f

end

end CategoricalEquivalenceConverseImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``IsofibrationKernel.categoricalEquivalences_of_isCategoricalEquivalence,
  ``IsofibrationKernel.isCategoricalEquivalence_iff_categoricalEquivalences,
  ``isofibrationKernel,
  ``SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
  ``SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences]
