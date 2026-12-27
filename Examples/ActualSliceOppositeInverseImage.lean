module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalBivariateSections
import all Examples.CofilteredSliceConeComparison
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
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

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along the moving finite inclusion, the exact opposite transport and the
canonical space coefficient extend to one marked bivariate cylinder. -/
theorem actualSliceOppositeCanonicalCylinder_finiteInclusion
    {ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{0})
      (oppositeOfClassifier (ψ ≫ LTop.{0}.ι))) :
    let B := sliceClassifierSpaces.{0}
    let U := SSet.uliftFunctor.{2, 1}
    let I := (Δ[1] : SSet.{2})
    let a := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let d : I ⟶ B := (uliftStdIso.{1, 2} ⦋1⦌).inv ≫ U.map a
    let S := (LTop.{0} : SSet.{2}).op
    let b := actualSliceOppositeBase ψ
    let χ := b ≫ SSet.opFunctor.map LTop.{0}.ι
    let D : SmallQuasicategory.{1} := ⟨spaces.{0}, inferInstance⟩
    let K := U.obj spaces.{0}.op
    let J := MarkedSSet.flat.obj K
    let Z := lTopMarkedFibration.{0}
    let P := Over.mk (lTopInverseImageCoeffProj spaces.{0})
    let Q := Over.mk (MarkedSSet.coefficientProjection K Z)
    let j := lTopInverseImageCoefficientInclusion spaces.{0}
    let C := Over.mk (fst I I ≫ d ≫ b)
    ∃ (r : Over.mk (𝟙 B) ⟶ classifierCoefficientOver χ D)
      (M : Over S) (f : M ⟶ lTopOppositeRepresentableSpaceCoefficient.{0}) (g : M ⟶ Q)
      (z : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj M) (t : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj P)
      (F : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver S).obj C) J ⟶ Z),
      SimplicialHomotopicOver (z ≫ (Over.pullback b).map f) (r ≫ actualSliceOppositeRepresentableCoefficientMap ψ) ∧
      z ≫ (Over.pullback b).map g = t ≫ (Over.pullback b).map j ∧
      (SSet.ι₀ (X := I) ▷ K) ≫ F.left.hom =
        (d ▷ K) ≫ (actualSliceOppositeCoefficientFamily (𝟙 B) (t ≫ (Over.pullback b).map j)).left.hom ∧
      (SSet.ι₁ (X := I) ▷ K) ≫ F.left.hom =
        (d ▷ K) ≫ (actualSliceOppositeCoefficientFamily (𝟙 B) (chosenSliceOppositeSpacesCoefficient
          (ψ := ψ) (𝟙 B))).left.hom := by
  intro B U I a d S b χ D K J Z P Q j C
  obtain ⟨_, r, _, M, f, g, z, t, _, _, hL, hR⟩ :=
    exists_actualSliceOppositeInverseImageCoefficientSection hψ
  let s := t ≫ (Over.pullback b).map j
  let c := chosenSliceOppositeSpacesCoefficient (ψ := ψ) (𝟙 B)
  have H := homotopicOver_actualSliceOppositeSpacesCoefficient_chosen (ψ := ψ) (𝟙 B) t
  obtain ⟨G, h₀, h₁⟩ := exists_actualSliceOppositeCoefficientFamily_markedCylinder (𝟙 B) s c H
  let d' : C ⟶ Over.mk (fst B I ≫ (𝟙 B ≫ b)) := Over.homMk (d ▷ I) (by
    change (d ▷ I) ≫ fst B I ≫ (𝟙 B ≫ b) = fst I I ≫ d ≫ b
    rw [whiskerRight_fst_assoc]
    have hb : 𝟙 B ≫ b = b := Category.id_comp b
    rw [hb])
  let A := MarkedSSet.sharpOver S
  let F := MarkedSSet.diagramParameterMap (A.map d') (𝟙 J) ≫ G
  have hF : F.left.hom = ((d ▷ I) ▷ K) ≫ G.left.hom := by
    change ((((A.map d').left ⊗ₘ 𝟙 J) ≫ G.left).hom) = _
    rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id]
    rfl
  have e₀ : (SSet.ι₀ (X := B) ▷ K) ≫ G.left.hom =
      (actualSliceOppositeCoefficientFamily (𝟙 B) s).left.hom := by
    have h := congrArg (fun f ↦ f.left.hom) h₀
    change ((((MarkedSSet.sharp.map (SSet.ι₀ (X := B))) ⊗ₘ 𝟙 J) ≫ G.left).hom) = _ at h
    rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id] at h
    exact h
  have e₁ : (SSet.ι₁ (X := B) ▷ K) ≫ G.left.hom =
      (actualSliceOppositeCoefficientFamily (𝟙 B) c).left.hom := by
    have h := congrArg (fun f ↦ f.left.hom) h₁
    change ((((MarkedSSet.sharp.map (SSet.ι₁ (X := B))) ⊗ₘ 𝟙 J) ≫ G.left).hom) = _ at h
    rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id] at h
    exact h
  refine ⟨r, M, f, g, z, t, F, hL, hR, ?_, ?_⟩
  · rw [hF, ← Category.assoc, ← comp_whiskerRight, SSet.ι₀_comp, comp_whiskerRight, Category.assoc, e₀]
  · rw [hF, ← Category.assoc, ← comp_whiskerRight, SSet.ι₁_comp, comp_whiskerRight, Category.assoc, e₁]

end Examples.ActualSliceOppositeInverseImage
