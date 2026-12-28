module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceIdentitySectionPair
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import all Examples.CofilteredSliceConeComparison

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.SliceClassification LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceGraphEquivalence

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full mapping fiber containing the point-to-two-point inclusion
maps to section pairs by the actual graph, retaining the same inverse
image at every map in the fiber. -/
theorem exists_graphEquivalence_finiteInclusion :
    let C := spaces.{0}
    let I := (Δ[1] : SSet.{1})
    let K := spaces.ofKan (discreteKan (Fin 1))
    let L := spaces.ofKan (discreteKan (Fin 2))
    let A := (Δ[0] : SSet.{1})
    let e : I ⟶ C := SSet.yonedaEquiv.symm
      Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let T := cylinderMappingFiber K L
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{1}) ⟶ C)
    let i : P ⟶ (ihom I).obj C := pullback.fst _ _
    let Q := fixedTargetArrowFiber (SSet.const L : A ⟶ C)
    let q := overcategoryToFixedTargetArrowFiber (SSet.const L : A ⟶ C)
    let m : T ⟶ (ihom I).obj C := pullback.fst _ _
    ∃ (v : A ⟶ T) (t : (Δ[2] : SSet.{1}) ⟶ (ihom ((ihom I).obj C)).obj ((ihom I).obj C))
      (φ : C ⟶ P) (hφ : IsInverseImageFunctor φ) (x : P _⦋0⦌)
      (g : T ⟶ cylinderMappingFiber x (φ.app _ L)) (d : T ⟶ sectionPairs L P),
      cylinderFamilyPrism v = snd A I ≫ e ∧
      cylinderFamilyPrism g ≫ i = (m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
      HasSimplicialHomotopyInverse g ∧
      d ≫ pullback.fst _ _ ≫ (pointedObjects P).ι = g ≫ pullback.fst _ _ ∧
      d ≫ pullback.snd _ _ = SSet.const (inverseImageVertex hφ) ∧
      categoricalEquivalences d ∧
      (∃ (ψ : C ⟶ Q) (hψ : IsInverseImageFunctor ψ) (z : Q _⦋0⦌) (hz : IsFinal Q z)
        (hq : IsInverseImageFunctor q) (δ : Edge z (ψ.app _ L)),
        SSet.yonedaEquiv.symm δ.edge ≫ pullback.fst _ _ =
          lift (SSet.const L ≫ curry (snd I C)) (𝟙 I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        IsMapOfSectionPairs (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces L)
          (.of_geometricMorphism (spaceSliceMorphism L)) (actualSliceCanonicalUnitEdge L)
          (isFinal_overcategoryVertex_id L) hψ δ hz hq) ∧
      ∀ f : T ⟶ (inverseImageFunctors (spaceSliceTopos L) P : SSet.{1}),
        AreHomotopic (f ≫ sectionComparison (.of_geometricMorphism (spaceSliceMorphism L))
          (actualSliceCanonicalUnitEdge L) (isFinal_overcategoryVertex_id L) P) d →
        categoricalEquivalences f := by
  intro C I K L A e T P i Q q m
  let a : A ⟶ (ihom I).obj C := curry (fst I A ≫ e)
  have ha₀ : a ≫ arrowEndpoint C 0 = SSet.const K := by
    rw [show a = curry (fst I A ≫ e) from rfl, curry_arrowEndpoint, leftCylinderEndpoint, lift_fst_assoc]
    simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_symm_zero] using
      Examples.CofilteredSliceConeComparison.finiteInclusion.δ_one_yonedaEquiv_symm
  have ha₁ : a ≫ arrowEndpoint C 1 = SSet.const L := by
    rw [show a = curry (fst I A ≫ e) from rfl, curry_arrowEndpoint, leftCylinderEndpoint, lift_fst_assoc]
    simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_symm_zero] using
      Examples.CofilteredSliceConeComparison.finiteInclusion.δ_zero_yonedaEquiv_symm
  have hPair : a ≫ arrowEndpoints C = SSet.const (K, L) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [arrowEndpoints, Category.assoc, lift_fst, SSet.const_comp]
      exact ha₀
    · rw [arrowEndpoints, Category.assoc, lift_snd, SSet.const_comp]
      exact ha₁
  let v : A ⟶ T := pullback.lift a (𝟙 A) (by simpa using hPair)
  have hv : cylinderFamilyPrism v = snd A I ≫ e := by
    rw [cylinderFamilyPrism, cylinderMappingFiberHomEquiv_uncurry, pullback.lift_fst, uncurry_curry,
      braiding_hom_fst_assoc]
  obtain ⟨j, l, _, hj, hJ, hEnd, hCoeff, hCart, hc, _, _, _⟩ :=
    exists_coherentActualSliceCoefficientSection.{0}
  obtain ⟨t, h₀, _, hInput, hVert, hStart, _, _⟩ :=
    exists_actualSliceGraphTriangle.{0} j l hj hJ hEnd hCoeff hCart hc
  obtain ⟨hφ, x, g, d, _, hg, hd₀, hd₁, hInv, hd, hTest⟩ :=
    exists_actualSliceFixedPair_sectionPair_equivalence K L
      j l hj hJ hEnd hCoeff hCart t h₀ hVert hStart hInput
  obtain ⟨hψ, hz, hq, δ, hδ, hPair⟩ :=
    exists_actualSliceIdentitySectionPair L j l hj hJ hEnd hCoeff hCart t h₀ hVert hStart hInput
  exact ⟨v, t, _, hφ, x, g, d, hv, hg, hInv, hd₀, hd₁, hd, ⟨_, hψ, _, hz, hq, δ, hδ, hPair⟩, hTest⟩

end Examples.ActualSliceGraphEquivalence
