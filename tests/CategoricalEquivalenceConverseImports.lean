module

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
Narrow-import witnesses for `HigherToposTheory.Chapter4.CategoricalEquivalenceConverse`. Run with
`lake env lean -DwarningAsError=true tests/CategoricalEquivalenceConverseImports.lean` after
building the Book.

The module alone supplies the premise `IsofibrationKernel` (hub #1864), the comparison of full
faithfulness in the sense of HTT Definition 1.2.10.1 with homotopy inverses on right mapping
spaces, and HTT Proposition 2.2.5.8 under the premise. This file is itself a module, so it sees
only what the module exports; in particular the definition of `IsofibrationKernel` unfolds here.
The axiom audit lists each declaration credited in the ledger by this unit.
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

example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) :
    SimplicialMap.IsFullyFaithful p ↔
      ∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse (rightMappingSpaceMap p x y) :=
  SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap p

example (hK : IsofibrationKernel.{u}) {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SimplicialMap.IsCategoricalEquivalence f) : categoricalEquivalences f :=
  hK.categoricalEquivalences_of_isCategoricalEquivalence f hf

example (hK : IsofibrationKernel.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    SimplicialMap.IsCategoricalEquivalence f ↔ categoricalEquivalences f :=
  hK.isCategoricalEquivalence_iff_categoricalEquivalences f

end

end CategoricalEquivalenceConverseImportTests

/-! ### Axiom audit -/

-- The premise (hub #1864): a definition, not an axiom.
#print axioms IsofibrationKernel
-- HTT Definition 1.2.10.1 through right mapping spaces.
#print axioms SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
-- HTT Proposition 2.2.5.8, under the premise.
#print axioms IsofibrationKernel.categoricalEquivalences_of_isCategoricalEquivalence
#print axioms IsofibrationKernel.isCategoricalEquivalence_iff_categoricalEquivalences
