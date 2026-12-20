module

import all HigherToposTheory.Chapter4.SpacesColimitExistence
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter4.PointedEvaluationTriangles
import all HigherToposTheory.Chapter2.RightMappingComparison
import all HigherToposTheory.Chapter2.RightMappingSpaces
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {K : SSet.{u + 1}} (q : simplicialRightCone K ⟶ spaces.{u})
  {y : spaces.{u} _⦋0⦌}
  (hy : simplicialRightConePoint.app K ≫ q = (SSet.const y : Δ[0] ⟶ spaces.{u}))

private abbrev jBase := simplicialRightConeDiagram.app K
private abbrev jApex := simplicialRightConePoint.app K

private def specifiedConeMap :
    K ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ spaces.{u}) :=
  (simplicialOvercategoryHomEquiv _ _).symm ⟨q, hy⟩

set_option backward.isDefEq.respectTransparency false in
private theorem specifiedConeMap_projection :
    specifiedConeMap q hy ≫ simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ spaces.{u}) =
      jBase ≫ q := by
  rw [simplicialOvercategoryProjection_homEquiv, specifiedConeMap, Equiv.apply_symm_apply]
  rfl

private def specifiedConeSlice :
    Over.mk (jBase ≫ q) ⟶ Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ spaces.{u})) :=
  Over.homMk (specifiedConeMap q hy) (specifiedConeMap_projection q hy)

/-- The map into the pointed fibre induced by the actual right cone and
its canonical section of the representable over its base. -/
def specifiedColimitFibreMap :
    pullback (jBase ≫ q) pointedSpacesProjection ⟶ pointedSpaceFiber y :=
  mappingAdjoint pointedSpacesProjection (specifiedConeSlice q hy ≫ pointedMappingYoneda y)

private def specifiedConeLift :
    simplicialRightCone K ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ spaces.{u}) :=
  simplicialJoinBifunctor.map (specifiedConeMap q hy ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ pointOvercategoryCone y

set_option backward.isDefEq.respectTransparency false in
private theorem specifiedConeLift_base :
    jBase ≫ specifiedConeLift q hy = specifiedConeMap q hy := by
  change simplicialJoinInl K Δ[0] ≫ _ = _
  rw [specifiedConeLift, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    pointOvercategoryCone_zero, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem specifiedConeLift_apex :
    jApex ≫ specifiedConeLift q hy = actualPointOvercategoryIdentity y := by
  change simplicialJoinInr K Δ[0] ≫ _ = _
  rw [specifiedConeLift, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    pointOvercategoryCone_one]

set_option backward.isDefEq.respectTransparency false in
private theorem specifiedConeLift_projection :
    specifiedConeLift q hy ≫ simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ spaces.{u}) = q := by
  rw [specifiedConeLift, Category.assoc, pointOvercategoryCone_projection]
  have h := simplicialOvercategoryHomEquiv_naturality (SSet.const y : Δ[0] ⟶ spaces.{u})
    (specifiedConeMap q hy) (𝟙 (simplicialOvercategory (SSet.const y : Δ[0] ⟶ spaces.{u})))
  rw [Category.comp_id] at h
  rw [← h, specifiedConeMap, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The geometric test for a specified cone uses the original map into its
pointed apex fibre, without replacing the cone by a chosen colimit cone. -/
theorem isColimitDiagram_of_geometric_specifiedColimitFibreMap
    (h : simplicialGeometricWeakEquivalences (specifiedColimitFibreMap q hy)) :
    IsColimitDiagram q := by
  let p := pointedSpacesProjection.{u}
  let t := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let R := Over.mk (simplicialOvercategoryProjection t)
  let j := pointedMappingYoneda y
  let k : Over.mk q ⟶ R := Over.homMk (specifiedConeLift q hy) (specifiedConeLift_projection q hy)
  let bi : Over.mk (jBase ≫ q) ⟶ Over.mk q := Over.homMk jBase rfl
  let vi : Over.mk t ⟶ Over.mk q := Over.homMk jApex hy
  let d := mappingAdjoint p (k ≫ j)
  have hbi : bi ≫ k = specifiedConeSlice q hy := Over.OverMorphism.ext (specifiedConeLift_base q hy)
  have hvi : vi ≫ k ≫ j = pointedMappingIdentity y := by
    rw [← Category.assoc]
    apply Over.OverMorphism.ext
    change (jApex ≫ specifiedConeLift q hy) ≫ j.left = _
    rw [specifiedConeLift_apex]
    exact pointedMappingYoneda_identity y
  have hbd : ((Over.pullback p).map bi).left ≫ d = specifiedColimitFibreMap q hy := by
    change ((Over.pullback p).map bi).left ≫ mappingAdjoint p (k ≫ j) = _
    rw [← mappingAdjoint_comp, ← Category.assoc, hbi]
    rfl
  have hvd : ((Over.pullback p).map vi).left ≫ d = 𝟙 (pointedSpaceFiber y) := by
    change ((Over.pullback p).map vi).left ≫ mappingAdjoint p (k ≫ j) = _
    rw [← mappingAdjoint_comp, hvi]
    exact pointedMappingIdentity_adjoint y
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hp : leftFibrations (pullback.snd p q) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p q) leftFibrations_pointedSpacesProjection
  have hwv : W ((Over.pullback p).map vi).left :=
    (geometric_overPullbackMap_iff p vi).2
      (simplicialGeometricWeakEquivalences_of_isCofinal
        (isCofinal_leftFibration_rightCone_apexInclusion (pullback.snd p q) hp))
  have hd : W d := W.of_precomp _ _ hwv (hvd.symm ▸ W.id_mem _)
  apply isColimitDiagram_of_geometric_pointedBaseInclusion
  apply (geometric_overPullbackMap_iff p bi).1
  exact W.of_postcomp _ _ hd (hbd.symm ▸ h)

private theorem terminalEvaluation_isIso {A Y : SSet.{u}} (hA : IsTerminal A) :
    IsIso ((ihom.ev A).app Y) := by
  let e : A ≅ 𝟙_ SSet.{u} :=
    hA.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let u := (unitNatIso.app Y).hom
  have hu : uncurry u = (λ_ Y).hom := by
    change uncurry (curry (λ_ Y).hom) = _
    exact uncurry_curry _
  have h : IsIso ((𝟙_ SSet.{u}) ◁ u ≫ (ihom.ev (𝟙_ SSet.{u})).app Y) := by
    rw [← uncurry_eq, hu]
    infer_instance
  have h₀ : IsIso ((ihom.ev (𝟙_ SSet.{u})).app Y) :=
    IsIso.of_isIso_comp_left ((𝟙_ SSet.{u}) ◁ u) _
  let f := (pre e.inv).app Y
  have hf : IsIso f :=
    inferInstanceAs (IsIso (((internalHom (C := SSet.{u})).map e.inv.op).app Y))
  have h₁ : (𝟙_ SSet.{u}) ◁ f ≫ (ihom.ev (𝟙_ SSet.{u})).app Y =
      e.inv ▷ _ ≫ (ihom.ev A).app Y := by
    rw [← uncurry_eq, uncurry_pre]
  have h₂ : IsIso (e.inv ▷ _ ≫ (ihom.ev A).app Y) := h₁ ▸ inferInstance
  exact IsIso.of_isIso_comp_left (e.inv ▷ _) _

/-- A weak equivalence into the mapping complex with contractible source
remains a weak equivalence when interpreted as its evaluation family. -/
theorem geometric_uncurry_of_contractibleSource {A Y T U : SSet.{u}}
    [Y.KanComplex] (e : U ⟶ A) (hu : IsTerminal U) (he : HasSimplicialHomotopyInverse e)
    (f : T ⟶ (ihom A).obj Y) (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (uncurry f) := by
  have ha : simplicialGeometricWeakEquivalences (e ▷ T) :=
    simplicialGeometricWeakEquivalences_tensor e (𝟙 T)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse he)
      (MorphismProperty.id_mem _ _)
  let g := f ≫ (pre e).app Y
  have hg : simplicialGeometricWeakEquivalences g :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_pre_app Y he))
  have hUg : simplicialGeometricWeakEquivalences (U ◁ g) :=
    simplicialGeometricWeakEquivalences_tensor (𝟙 U) g (MorphismProperty.id_mem _ _) hg
  have : IsIso ((ihom.ev U).app Y) := terminalEvaluation_isIso hu
  have hcomp : simplicialGeometricWeakEquivalences (uncurry g) := by
    rw [uncurry_eq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hUg (MorphismProperty.of_isIso _ _)
  dsimp only [g] at hcomp
  rw [uncurry_pre_app] at hcomp
  have : simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ ha hcomp

section ConstantPoint

private abbrev W := spaces.ofKan onePointSpace.{u}

private abbrev V := SSet.const (X := (Δ[0] : SSet.{u + 1})) W

private abbrev S := pointedSpacesProjection.{u}

private abbrev E := pointedSpaceFiber W

private abbrev sampleCone {K : SSet.{u + 1}} (Y : KanCat.{u})
    (f : K ⟶ rightMappingSpace W (spaces.ofKan Y)) :=
  (rightMappingSpaceHomEquiv K W (spaces.ofKan Y) f).val

set_option backward.isDefEq.respectTransparency false in
private theorem sampleCone_base {K : SSet.{u + 1}} (Y : KanCat.{u})
    (f : K ⟶ rightMappingSpace W (spaces.ofKan Y)) :
    jBase ≫ sampleCone Y f = SSet.const W :=
  (rightMappingSpaceHomEquiv K W (spaces.ofKan Y) f).property.1

private theorem sampleCone_apex {K : SSet.{u + 1}} (Y : KanCat.{u})
    (f : K ⟶ rightMappingSpace W (spaces.ofKan Y)) :
    jApex ≫ sampleCone Y f = SSet.const (spaces.ofKan Y) :=
  (rightMappingSpaceHomEquiv K W (spaces.ofKan Y) f).property.2

private theorem sampleConeMap_eq {K : SSet.{u + 1}} (Y : KanCat.{u})
    (f : K ⟶ rightMappingSpace W (spaces.ofKan Y)) :
    specifiedConeMap (sampleCone Y f) (sampleCone_apex Y f) =
      f ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) (spaces.ofKan Y))) V := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  change (simplicialOvercategoryHomEquiv _ _
    ((simplicialOvercategoryHomEquiv _ _).symm ⟨sampleCone Y f, sampleCone_apex Y f⟩)).val = _
  rw [Equiv.apply_symm_apply]
  have h := rightMappingSpaceHomEquiv_val f
  exact h

set_option backward.isDefEq.respectTransparency false in
private def sampleConeBaseTotalIso {K : SSet.{u + 1}} (Y : KanCat.{u})
    (f : K ⟶ rightMappingSpace W (spaces.ofKan Y)) :
    E ⊗ K ≅ pullback (jBase ≫ sampleCone Y f) S where
  hom := pullback.lift (snd _ _) (fst _ _ ≫ pullback.snd V S) (by
    rw [sampleCone_base, SSet.comp_const, Category.assoc, ← pullback.condition, SSet.comp_const]
    exact (SSet.comp_const _ _).symm)
  inv := lift (pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (pullback.snd _ _) (by
    have h := congrArg (fun k : K ⟶ spaces.{u} ↦ pullback.fst (jBase ≫ sampleCone Y f) S ≫ k)
      (sampleCone_base Y f)
    rw [SSet.comp_const, ← pullback.condition (f := jBase ≫ sampleCone Y f) (g := S), h, SSet.comp_const])) (pullback.fst _ _)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    · rw [Category.assoc, lift_snd, pullback.lift_fst, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact lift_snd _ _
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, lift_fst, pullback.lift_snd, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem sampleConeBaseTotalIso_family {K : SSet.{u + 1}} (Y : KanCat.{u})
    (f : K ⟶ rightMappingSpace W (spaces.ofKan Y)) :
    (sampleConeBaseTotalIso Y f).hom ≫ ((Over.pullback S).map (specifiedConeSlice _ (sampleCone_apex Y f))).left =
      mappingRightFiberFamily S (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) (spaces.ofKan Y)))
        V f := by
  let a := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) (spaces.ofKan Y))
  let q := sampleCone Y f
  let v := (sampleConeBaseTotalIso Y f).hom
  have h₀ : v ≫ pullback.fst (jBase ≫ q) S = snd E K := pullback.lift_fst _ _ _
  have h₁ : v ≫ pullback.snd (jBase ≫ q) S = fst E K ≫ pullback.snd V S := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst]
    change v ≫ pullback.fst (jBase ≫ q) S ≫ specifiedConeMap q (sampleCone_apex Y f) =
      mappingRightFiberFamily S a V f ≫ pullback.fst a S
    rw [mappingRightFiberFamily_fst, ← Category.assoc v, h₀, sampleConeMap_eq]
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd]
    change v ≫ pullback.snd (jBase ≫ q) S = mappingRightFiberFamily S a V f ≫ pullback.snd a S
    rw [mappingRightFiberFamily_snd, h₁]

set_option backward.isDefEq.respectTransparency false in
/-- A mapping family from the one-point space that is a weak equivalence
on the cone's parameter gives the specified colimit of the constant point
diagram. -/
theorem isColimitDiagram_constantPoint_of_rightMappingFamily {K : SSet.{u + 1}} (Y : KanCat.{u})
    (f : K ⟶ rightMappingSpace W (spaces.ofKan Y)) (hf : simplicialGeometricWeakEquivalences f) :
    IsColimitDiagram (sampleCone Y f) := by
  let q := sampleCone Y f
  let hy := sampleCone_apex Y f
  let y := spaces.ofKan Y
  let m := f ≫ pointedMappingYonedaFiberMap onePointSpace Y ≫
    (mappingRightFibrationFiberIso S (pointedSpaceFiber y) V).hom
  have hm : simplicialGeometricWeakEquivalences m :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse (pointedMappingYonedaFiberMap_inverse _ _))
        (MorphismProperty.of_isIso _ _))
  let U := (SSet.uliftFunctor.{u + 1,u}).obj onePointSpace.{u}.obj
  have hU : IsTerminal U :=
    (Functor.isTerminalConst _ Types.isTerminalPUnit).isTerminalObj SSet.uliftFunctor
  let : (pointedSpaceFiber y).KanComplex := pointedSpaceFiber_kan y
  have huncurry : simplicialGeometricWeakEquivalences (uncurry m) :=
    geometric_uncurry_of_contractibleSource (liftedSpaceToPointedFiber onePointSpace) hU
      (liftedSpaceToPointedFiber_inverse _) m hm
  have hcomp : uncurry m = (sampleConeBaseTotalIso Y f).hom ≫ specifiedColimitFibreMap q hy := by
    rw [show uncurry m = _ from
      mappingRightFibrationFiberIso_uncurry S _ V (pointedMappingYoneda y) f]
    rw [← sampleConeBaseTotalIso_family Y f, Category.assoc, ← mappingAdjoint_comp]
    rfl
  apply isColimitDiagram_of_geometric_specifiedColimitFibreMap q hy
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (sampleConeBaseTotalIso Y f).hom, ← hcomp]
  exact huncurry

end ConstantPoint

end

end HigherToposTheory
