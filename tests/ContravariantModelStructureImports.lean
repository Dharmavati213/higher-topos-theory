import HigherToposTheory.Chapter2.ContravariantModelStructure

/-!
Narrow-import API checks for the contravariant classes of HTT Remark 2.1.4.12 and the duals of
Lemma 2.1.4.6 and Proposition 2.1.4.9. Run with
`lake env lean -DwarningAsError=true tests/ContravariantModelStructureImports.lean`
after building the Book.
-/

open CategoryTheory MorphismProperty HigherToposTheory
open scoped Simplicial

universe u

namespace ContravariantModelStructureImportTests

noncomputable section

example (S : SSet.{u}) : Over S ⥤ Over S.op := overOpFunctor S

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    ((overOpFunctor S).map f).left = SSet.opFunctor.map f.left :=
  rfl

end

end ContravariantModelStructureImportTests

example : List Lean.Name := [
  ``HigherToposTheory.contravariantCofibrations_iff,
  ``HigherToposTheory.contravariantCofibrations_iff_op,
  ``HigherToposTheory.contravariantHEquivalences_iff,
  ``HigherToposTheory.contravariantHFibrations_iff,
  ``HigherToposTheory.isLeftAnodyne_op_of_isRightAnodyne,
  ``HigherToposTheory.contravariantHEquivalences_of_isRightAnodyne,
  ``HigherToposTheory.mono_of_isRightAnodyne,
  ``HigherToposTheory.contravariantCofibrations_inf_contravariantHEquivalences_of_isRightAnodyne,
  ``HigherToposTheory.isRightFibration_of_contravariantHFibrations,
  ``HigherToposTheory.isRightFibration_hom_of_contravariantHFibrations]
