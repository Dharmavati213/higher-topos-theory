module

public import HigherToposTheory.Chapter2.CovariantModelStructure
import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# The contravariant classes over a simplicial set

[HTT Remark 2.1.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=89)
(April 9, 2017, printed p. 71) introduces the contravariant classes in the category of
simplicial sets over `S`. Here they are morphism properties of `Over S`, obtained by reversing
simplices with `overOpFunctor S : Over S ⥤ Over Sᵒᵖ`, which applies `SSet.opFunctor` to the
total space and to the structure map.

* `contravariantCofibrations S`: the underlying simplicial map is a monomorphism.
* `contravariantHEquivalences S`: the reversed map over `Sᵒᵖ` is a covariant equivalence in the
  printed sense (`covariantHEquivalences`).
* `contravariantHFibrations S`: the reversed map over `Sᵒᵖ` is a covariant fibration in the
  printed sense (`covariantHFibrations`).

The cofibrations are also the maps whose reversal is a covariant cofibration over `Sᵒᵖ`
(`contravariantCofibrations_iff_op`), since reversal is an equivalence of simplicial sets.

Reversal turns right anodyne maps into left anodyne maps and exchanges right and left
fibrations (HTT Remark 2.0.0.7). Hence the duals of HTT Lemma 2.1.4.6 and Proposition 2.1.4.9
hold: right anodyne maps over `S` are contravariant cofibrations and contravariant
equivalences, contravariant fibrations are right fibrations, and a contravariantly fibrant
object of `Over S` has a right fibration as its structure map.

The remark also asserts that these classes form a model structure on simplicial sets over `S`,
with the duals of Propositions 2.1.4.8 and 2.1.4.10. These rest on HTT Proposition 2.1.4.7
and are not proved here.
-/

public section

open CategoryTheory MorphismProperty
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}}

/-- Reversing simplices sends a simplicial set over `S` to a simplicial set over `Sᵒᵖ`. -/
abbrev overOpFunctor (S : SSet.{u}) : Over S ⥤ Over S.op :=
  Over.post SSet.opFunctor

/-- Contravariant cofibrations over `S`: maps whose underlying simplicial map is a
monomorphism (HTT Remark 2.1.4.12 (C)). -/
def contravariantCofibrations (S : SSet.{u}) : MorphismProperty (Over S) :=
  (monomorphisms SSet.{u}).inverseImage (Over.forget S)

/-- Contravariant equivalences over `S` as printed in HTT Remark 2.1.4.12 (W): maps whose
reversal over `Sᵒᵖ` is a covariant equivalence in the printed sense of HTT Definition 2.1.4.5. -/
def contravariantHEquivalences (S : SSet.{u}) : MorphismProperty (Over S) :=
  (covariantHEquivalences S.op).inverseImage (overOpFunctor S)

/-- Contravariant fibrations over `S` as printed in HTT Remark 2.1.4.12 (F): maps whose
reversal over `Sᵒᵖ` is a covariant fibration in the printed sense of HTT Definition 2.1.4.5. -/
def contravariantHFibrations (S : SSet.{u}) : MorphismProperty (Over S) :=
  (covariantHFibrations S.op).inverseImage (overOpFunctor S)

theorem contravariantCofibrations_iff {X Y : Over S} (f : X ⟶ Y) :
    contravariantCofibrations S f ↔ Mono f.left :=
  Iff.rfl

theorem contravariantHEquivalences_iff {X Y : Over S} (f : X ⟶ Y) :
    contravariantHEquivalences S f ↔ covariantHEquivalences S.op ((overOpFunctor S).map f) :=
  Iff.rfl

theorem contravariantHFibrations_iff {X Y : Over S} (p : X ⟶ Y) :
    contravariantHFibrations S p ↔ covariantHFibrations S.op ((overOpFunctor S).map p) :=
  Iff.rfl

/-- A map over `S` is a contravariant cofibration exactly when its reversal is a covariant
cofibration over `Sᵒᵖ`: reversal is an equivalence, so it preserves and reflects
monomorphisms. -/
theorem contravariantCofibrations_iff_op {X Y : Over S} (f : X ⟶ Y) :
    contravariantCofibrations S f ↔ covariantCofibrations S.op ((overOpFunctor S).map f) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact (SSet.opFunctor.mono_map_iff_mono f.left).symm.trans
    (covariantCofibrations_iff ((overOpFunctor S).map f)).symm

/-- Reversing simplices sends right anodyne maps to left anodyne maps (HTT Remark 2.0.0.7). -/
theorem isLeftAnodyne_op_of_isRightAnodyne {A B : SSet.{u}} {f : A ⟶ B}
    (hf : IsRightAnodyne f) : IsLeftAnodyne (SSet.opFunctor.map f) :=
  (isLeftAnodyne_iff_op_isRightAnodyne _).2 fun _ _ p hp ↦
    (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoOfNatIso SSet.opFunctorCompOpFunctorIso (Arrow.mk f)) p).2 (hf p hp)

/-- Dual of HTT Lemma 2.1.4.6 (HTT Remark 2.1.4.12). Every right anodyne map over `S` is a
contravariant equivalence in the printed sense: its reversal is left anodyne over `Sᵒᵖ`. -/
theorem contravariantHEquivalences_of_isRightAnodyne {X Y : Over S} (f : X ⟶ Y)
    (hf : IsRightAnodyne f.left) : contravariantHEquivalences S f :=
  covariantHEquivalences_of_isLeftAnodyne _ (isLeftAnodyne_op_of_isRightAnodyne hf)

/-- Right anodyne maps are monomorphisms, since they are anodyne. -/
theorem mono_of_isRightAnodyne {A B : SSet.{u}} {f : A ⟶ B} (hf : IsRightAnodyne f) :
    Mono f :=
  anodyneExtensions_le_monomorphisms _
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_le_anodyneExtensions _
      ((isRightAnodyne_iff_rightAnodyneExtensions f).1 hf))

/-- Dual of HTT Proposition 2.1.4.9 (1) (HTT Remark 2.1.4.12). Every right anodyne map over `S`
is a contravariant cofibration and a contravariant equivalence in the printed sense. -/
theorem contravariantCofibrations_inf_contravariantHEquivalences_of_isRightAnodyne
    {X Y : Over S} (f : X ⟶ Y) (hf : IsRightAnodyne f.left) :
    (contravariantCofibrations S ⊓ contravariantHEquivalences S) f :=
  ⟨mono_of_isRightAnodyne hf, contravariantHEquivalences_of_isRightAnodyne f hf⟩

/-- Dual of HTT Proposition 2.1.4.9 (2) (HTT Remark 2.1.4.12). Every contravariant fibration
over `S` in the printed sense is a right fibration of the underlying simplicial sets. -/
theorem isRightFibration_of_contravariantHFibrations {X Y : Over S} {p : X ⟶ Y}
    (hp : contravariantHFibrations S p) : IsRightFibration p.left :=
  (isRightFibration_iff_op_isLeftFibration _).2 (isLeftFibration_of_covariantHFibrations hp)

/-- Dual of HTT Proposition 2.1.4.9 (3) (HTT Remark 2.1.4.12). If the map from `X` to the
terminal object `Over.mk (𝟙 S)` is a contravariant fibration in the printed sense, then the
structure map `X ⟶ S` is a right fibration. -/
theorem isRightFibration_hom_of_contravariantHFibrations {X : Over S}
    (t : X ⟶ Over.mk (𝟙 S)) (ht : contravariantHFibrations S t) : IsRightFibration X.hom := by
  have h : t.left = X.hom := by simpa using Over.w t
  exact h ▸ isRightFibration_of_contravariantHFibrations ht

end

end HigherToposTheory
