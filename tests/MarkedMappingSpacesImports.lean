import HigherToposTheory.Chapter3.MarkedMappingSpaces

/-!
Narrow-import regressions for the mapping spaces of HTT §3.1.3, Remark 3.1.3.1 and the first
assertion of Remark 3.1.3.4. Run with
`lake env lean -DwarningAsError=true tests/MarkedMappingSpacesImports.lean` after building the
Book.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedMappingSpacesImportTests

noncomputable section

/-! The marked core and the absolute mapping spaces. -/

example (K : SSet.{u}) (Z : MarkedSSet.{u}) :
    (sharp.obj K ⟶ Z) ≃ (K ⟶ (markedCore Z : SSet.{u})) :=
  sharpHomEquivMarkedCore K Z

example (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ MarkedSSet.flatMap X Y) ≃ (flat.obj K ⊗ X ⟶ Y) :=
  flatMapEquiv K X Y

example (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) ≃ (sharp.obj K ⊗ X ⟶ Y) :=
  sharpMapEquiv K X Y

/-! The mapping spaces over `S`. -/

example {S : SSet.{u}} (X Y : MarkedSSetOver S) (Z : MarkedSSet.{u}) :
    (Z ⟶ markedMapOver X Y) ≃ {φ : X.left ⊗ Z ⟶ Y.left // φ ≫ Y.hom = fst _ _ ≫ X.hom} :=
  markedMapOverEquiv X Y Z

example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u})) ≃
      {φ : flat.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  flatMapOverEquiv K X Y

example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃
      {φ : sharp.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  sharpMapOverEquiv K X Y

/-! Remark 3.1.3.1. -/

/-! Remark 3.1.3.4, first assertion. -/

end

end MarkedMappingSpacesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.edge_mem_markedCore_iff,
  ``HigherToposTheory.MarkedSSet.flatMap_eq,
  ``HigherToposTheory.MarkedSSet.range_le_flatMapOver_iff,
  ``HigherToposTheory.MarkedSSet.sharpMapOver_eq_preimage,
  ``HigherToposTheory.MarkedSSet.flatMapOver_eq_top_of_isTerminal,
  ``HigherToposTheory.MarkedSSet.rlp_markedAnodyne_markedMapOver,
  ``HigherToposTheory.MarkedSSet.mem_markedMapOver_marked_iff,
  ``HigherToposTheory.MarkedSSet.quasicategory_flatMapOver_natural,
  ``HigherToposTheory.MarkedSSet.isGreatest_kanSubcomplex_sharpMapOver_natural,
  ``HigherToposTheory.MarkedSSet.sharpMapOver_natural_eq_equivalenceCore,
  ``HigherToposTheory.MarkedSSet.hasLiftingProperty_markedMapOverPrecomp,
  ``HigherToposTheory.MarkedSSet.trivialKanFibrations_flatMapOverPrecomp_natural,
  ``HigherToposTheory.MarkedSSet.categoricalEquivalences_flatMapOverPrecomp]
