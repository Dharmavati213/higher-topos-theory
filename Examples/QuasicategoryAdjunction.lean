module

import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CategoricalEquivalences

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.QuasicategoryAdjunctionExamples

noncomputable section

private abbrev Point := (Δ[0] : SSet.{2})
private abbrev Interval := (Δ[1] : SSet.{2})
private abbrev endpoint (i : Fin 2) : Point ⟶ Interval := SSet.const (stdSimplex.obj₀Equiv.symm i)

private def endpointIso (i : Fin 2) : Point ≅ correspondenceFiber (𝟙 Interval) i where
  hom := pullback.lift (endpoint i) (𝟙 Point) (by rw [Category.comp_id, Category.id_comp])
  inv := pullback.snd _ _
  hom_inv_id := pullback.lift_snd _ _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      simpa only [Category.comp_id] using
        (pullback.condition (f := 𝟙 Interval) (g := endpoint i)).symm
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

private def correspondence : IntervalCorrespondence Point Point where
  total := Interval
  projection := 𝟙 Interval
  source := (endpointIso 0).hom
  target := (endpointIso 1).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

private def cylinder : correspondence.Cylinder correspondence.sourceInclusion correspondence.targetInclusion where
  hom := snd Point Interval
  over := Category.comp_id _
  atSource := by
    change IntervalCorrespondence.intervalFace Point 0 ≫ snd Point Interval =
      (endpointIso 0).hom ≫ pullback.fst (𝟙 Interval) (endpoint 0)
    rw [IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd]
    exact (pullback.lift_fst _ _ _).symm
  atTarget := by
    change IntervalCorrespondence.intervalFace Point 1 ≫ snd Point Interval =
      (endpointIso 1).hom ≫ pullback.fst (𝟙 Interval) (endpoint 1)
    rw [IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd]
    exact (pullback.lift_fst _ _ _).symm

/-- The identity functor on the point is adjoint to itself through the
identity of the walking arrow and its actual endpoint fibers. -/
example : IsQuasicategoryLeftAdjoint (𝟙 Point) (𝟙 Point) := by
  unfold IsQuasicategoryLeftAdjoint
  have hLeft : correspondence.IsAssociatedLeft (𝟙 Point) :=
    ⟨by simpa only [Category.id_comp] using cylinder, fun _ ↦
      isCartesianEdge_of_isIso (SSet.opFunctor.map (𝟙 Interval)) _⟩
  let : IsIso correspondence.source := by
    change IsIso (endpointIso 0).hom
    infer_instance
  let : InnerFibration correspondence.projection := (isCartesianFibration_of_isIso (𝟙 Interval)).innerFibration
  refine ⟨{ toIntervalCorrespondence := correspondence
            cartesian := isCartesianFibration_of_isIso (𝟙 Interval)
            cocartesian := correspondence.isCocartesianFibration_of_associatedLeft hLeft }, hLeft, ?_⟩
  exact ⟨by simpa only [Category.id_comp] using cylinder, fun _ ↦ isCartesianEdge_of_isIso (𝟙 Interval) _⟩

end

end HigherToposTheory.QuasicategoryAdjunctionExamples
