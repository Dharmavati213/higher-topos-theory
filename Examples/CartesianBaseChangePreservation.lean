module

import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory
open scoped Simplicial

namespace CartesianBaseChangePreservationExamples

private abbrev base := (Δ[2] : SSet.{0})
private abbrev walk := coherentIso.{0}
private abbrev face : (Δ[1] : SSet.{0}) ⟶ base := stdSimplex.δ (0 : Fin 3)
private noncomputable abbrev projection : base ⊗ walk ⟶ base := fst _ _

private noncomputable def sectionMap : base ⟶ base ⊗ walk :=
  lift (𝟙 base) (SSet.const coherentIso.x₀)

private theorem sectionMap_projection : sectionMap ≫ projection = 𝟙 base :=
  CartesianMonoidalCategory.lift_fst _ _

private noncomputable def faceEdge :
    (Δ[1] : SSet.{0}) ⟶ pullback (𝟙 base) face :=
  pullback.lift face (𝟙 _) (by rw [Category.comp_id, Category.id_comp])

-- Restrict the section through the walking isomorphism along the standard edge
-- from vertex 1 to vertex 2 of the base triangle.
example :
    IsCartesianEdge (pullback.snd projection face)
      (faceEdge ≫ baseChangeMap sectionMap_projection face) ∧
    IsCartesianEdge projection (face ≫ sectionMap) ∧
    (faceEdge ≫ baseChangeMap sectionMap_projection face) ≫ pullback.fst projection face =
      face ≫ sectionMap ∧
    (faceEdge ≫ baseChangeMap sectionMap_projection face) ≫ pullback.snd projection face =
      𝟙 (Δ[1] : SSet.{0}) := by
  have hRightSource : IsRightFibration (𝟙 base) :=
    (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.of_isIso _ _)
  have hRightTarget : IsRightFibration projection := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  obtain ⟨hp, hSource⟩ :=
    (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRightSource
  obtain ⟨hq, hTarget⟩ :=
    (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRightTarget
  have hTests := (isCartesianEdge_preservation_iff_baseChange_standardEdge hp hq
    sectionMap_projection).1 (fun e _ ↦ hTarget (e ≫ sectionMap))
  have hFace : IsCartesianEdge (pullback.snd (𝟙 base) face) faceEdge :=
    isCartesianEdge_of_isPullback (IsPullback.of_hasPullback (𝟙 base) face) faceEdge (hSource _)
  have hGlobal := (isCartesianEdge_preservation_iff_baseChange_standardEdge hp hq
    sectionMap_projection).2 hTests
  refine ⟨hTests face faceEdge hFace, hGlobal face (hSource face), ?_, ?_⟩
  · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc]
    exact congrArg (· ≫ sectionMap) (pullback.lift_fst _ _ _)
  · rw [Category.assoc, baseChangeMap_snd]
    exact pullback.lift_snd _ _ _

end CartesianBaseChangePreservationExamples
