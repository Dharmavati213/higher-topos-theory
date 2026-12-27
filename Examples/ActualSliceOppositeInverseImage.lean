module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all Examples.CofilteredSliceConeComparison

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceOppositeInverseImage

/-- Along the genuine point-to-two-point inclusion the actual bivariate
transport has a homotopy over the moving slice and an exact factorization
through the inverse-image coefficient fibration. -/
theorem actualSliceOppositeInverseImage_transport_finiteInclusion
    {ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{0})
      (oppositeOfClassifier (ψ ≫ LTop.{0}.ι))) :
    let B := sliceClassifierSpaces.{0}
    let U := SSet.uliftFunctor.{2, 1}
    let a := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let d : (Δ[1] : SSet.{2}) ⟶ B := (uliftStdIso.{1, 2} ⦋1⦌).inv ≫ U.map a
    let S := (LTop.{0} : SSet.{2}).op
    let b := actualSliceOppositeBase ψ
    let χ := b ≫ SSet.opFunctor.map LTop.{0}.ι
    let D : SmallQuasicategory.{1} := ⟨spaces.{0}, inferInstance⟩
    let Q := Over.mk (MarkedSSet.coefficientProjection (U.obj spaces.{0}.op) lTopMarkedFibration.{0})
    let Q' := Over.mk (lTopInverseImageCoeffProj spaces.{0})
    let d' : Over.mk d ⟶ Over.mk (𝟙 B) := Over.homMk d (Category.comp_id _)
    ∃ (r : Over.mk (𝟙 B) ⟶ classifierCoefficientOver χ D)
      (M : Over S) (f : M ⟶ lTopOppositeRepresentableSpaceCoefficient.{0}) (g : M ⟶ Q)
      (z : Over.mk d ⟶ (Over.pullback b).obj M) (t : Over.mk d ⟶ (Over.pullback b).obj Q'),
      SimplicialHomotopicOver (z ≫ (Over.pullback b).map f)
        (d' ≫ r ≫ actualSliceOppositeRepresentableCoefficientMap ψ) ∧
      z ≫ (Over.pullback b).map g =
        t ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion spaces.{0}) := by
  intro B U a d S b χ D Q Q' d'
  obtain ⟨_, r, _, M, f, g, z, t, _, _, hL, hR⟩ :=
    exists_actualSliceOppositeInverseImageCoefficientSection hψ
  refine ⟨r, M, f, g, d' ≫ z, d' ≫ t, ?_, ?_⟩
  · simpa only [Category.assoc] using hL.precomp d'
  · rw [Category.assoc, hR, Category.assoc]

end Examples.ActualSliceOppositeInverseImage
