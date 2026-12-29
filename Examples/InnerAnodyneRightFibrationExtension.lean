module

import HigherToposTheory.Chapter2.InnerAnodyneRightFibrationExtension
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev B := (Λ[2, 1] : SSet.{0})
private abbrev projection : B ⊗ coherentIso.{0} ⟶ B := fst B coherentIso

-- The base horn is not a quasicategory. The original walking-isomorphism
-- projection restricts exactly from a right fibration over the full triangle.
example : ¬ B.Quasicategory ∧ ∃ (Y : SSet.{0}) (q : Y ⟶ Δ[2]) (e : B ⊗ coherentIso ⟶ Y),
    rightFibrations q ∧ IsPullback e projection q (horn.{0} 2 1).ι := by
  have hProj : (monomorphisms SSet.{0}).rlp projection := coherentIso.rlp_cylinder_fst B
  have hp : rightFibrations projection := by
    rintro _ _ _ ⟨_, _⟩
    exact hProj _ inferInstance
  exact ⟨not_quasicategory_horn_two_one,
    exists_rightFibration_extension_of_innerAnodyne
      (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)) hp⟩
