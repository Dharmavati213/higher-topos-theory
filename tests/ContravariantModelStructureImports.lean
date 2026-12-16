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

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    contravariantCofibrations S f ↔ Mono f.left :=
  contravariantCofibrations_iff f

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    contravariantCofibrations S f ↔ covariantCofibrations S.op ((overOpFunctor S).map f) :=
  contravariantCofibrations_iff_op f

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    contravariantHEquivalences S f ↔ covariantHEquivalences S.op ((overOpFunctor S).map f) :=
  contravariantHEquivalences_iff f

example {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y) :
    contravariantHFibrations S p ↔ covariantHFibrations S.op ((overOpFunctor S).map p) :=
  contravariantHFibrations_iff p

example {A B : SSet.{u}} {f : A ⟶ B} (hf : IsRightAnodyne f) :
    IsLeftAnodyne (SSet.opFunctor.map f) :=
  isLeftAnodyne_op_of_isRightAnodyne hf

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) (hf : IsRightAnodyne f.left) :
    contravariantHEquivalences S f :=
  contravariantHEquivalences_of_isRightAnodyne f hf

example {A B : SSet.{u}} {f : A ⟶ B} (hf : IsRightAnodyne f) : Mono f :=
  mono_of_isRightAnodyne hf

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) (hf : IsRightAnodyne f.left) :
    (contravariantCofibrations S ⊓ contravariantHEquivalences S) f :=
  contravariantCofibrations_inf_contravariantHEquivalences_of_isRightAnodyne f hf

example {S : SSet.{u}} {X Y : Over S} {p : X ⟶ Y} (hp : contravariantHFibrations S p) :
    IsRightFibration p.left :=
  isRightFibration_of_contravariantHFibrations hp

example {S : SSet.{u}} {X : Over S} (t : X ⟶ Over.mk (𝟙 S))
    (ht : contravariantHFibrations S t) : IsRightFibration X.hom :=
  isRightFibration_hom_of_contravariantHFibrations t ht

end

end ContravariantModelStructureImportTests
