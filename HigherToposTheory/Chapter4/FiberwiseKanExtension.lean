module

import HigherToposTheory.Chapter4.FiberwiseKanExtensionCriterion
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionOpposite
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionMarkedBase
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import all HigherToposTheory.Chapter2.Bifibrations
public import HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps

/-!
# Fiberwise Kan extensions

HTT Proposition 4.3.3.10, April 9, 2017, printed pp. 290–292.
[Source](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=308).
A given left extension along a map of coCartesian fibrations over any simplicial base is left Kan exactly when its restriction to each strict vertex fiber is left Kan.
-/

section

open CategoryTheory Limits MorphismProperty Opposite CartesianMonoidalCategory MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.FiberwiseKanMap
open CartesianIntervalCorrespondence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private abbrev Interval := (Δ[1] : SSet.{u})

private theorem innerAnodyneExtensions_whiskerInterval {U V : SSet.{u}} {g : U ⟶ V}
    (hg : innerAnodyneExtensions g) : innerAnodyneExtensions (g ▷ Interval) := by
  have h := hg.whiskerLeft Interval
  let e : Arrow.mk (Interval ◁ g) ≅ Arrow.mk (g ▷ Interval) :=
    Arrow.isoMk (β_ Interval U) (β_ Interval V) (by
      apply CartesianMonoidalCategory.hom_ext <;> simp)
  exact (innerAnodyneExtensions.arrow_iso_iff e).1 h

private theorem oppositeInterval_involutive :
    SSet.opFunctor.map (stdSimplex.opIso.{u} ⦋1⦌).hom ≫ (stdSimplex.opIso ⦋1⦌).hom =
      (doubleOppositeIso Interval).hom := by
  let e := stdSimplex.opIso.{u} ⦋1⦌
  let b := e.inv ≫ SSet.opFunctor.map e.inv
  have h : b ≫ (doubleOppositeIso Interval).hom = 𝟙 Interval := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  apply (cancel_epi b).1
  rw [h]
  change (e.inv ≫ SSet.opFunctor.map e.inv) ≫ SSet.opFunctor.map e.hom ≫ e.hom = 𝟙 _
  rw [Category.assoc, ← SSet.opFunctor.map_comp_assoc, Iso.inv_hom_id,
    SSet.opFunctor.map_id, Category.id_comp, Iso.inv_hom_id]

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {δ : X ⟶ Y} (w : δ ≫ q = p)

private theorem oppositeCylinderMap_time :
    oppositeCylinderMap w ≫ rightRelativeProjection (q := q) (δ := δ) ≫ snd S.op Interval =
      SSet.opFunctor.map (LeftExtensionCylinder.projection δ) ≫ (stdSimplex.opIso ⦋1⦌).hom := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hTime : rightRelativeProjection (q := q) (δ := δ) ≫ snd S.op Interval =
      (totalOver (oppositeArrow (δ := δ))).hom := lift_snd _ _
  rw [hTime]
  apply ((LeftExtensionCylinder.isPushout δ).map SSet.opFunctor).hom_ext
  · rw [oppositeCylinderMap_prism_assoc, Over.w (cylinderOver (SSet.opFunctor.map δ)),
      ← SSet.opFunctor.map_comp_assoc, LeftExtensionCylinder.prismIn_projection]
    exact opPrismIso_snd X
  · rw [oppositeCylinderMap_target_assoc, Over.w (sourceOver (SSet.opFunctor.map δ)),
      ← SSet.opFunctor.map_comp_assoc, LeftExtensionCylinder.targetIn_projection]
    ext d a
    rfl

private theorem oppositePoint_imageVertex {B : SSet.{u}} (i : S ⟶ B) (s : S _⦋0⦌) :
    oppositePoint (point s) ≫ SSet.opFunctor.map i = oppositePoint (point (imageVertex i s)) := by
  rw [oppositePoint, oppositePoint, Category.assoc, ← SSet.opFunctor.map_comp]
  exact congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map ·) (SSet.const_comp s i)

private theorem comparesFiberCylinders_from_cartesianReplacement
    {B M : SSet.{u}} (i : S ⟶ B) (r : M ⟶ B.op ⊗ Interval)
    (j : (totalOver (oppositeArrow (δ := δ))).left ⟶ M)
    (hj : j ≫ r = rightRelativeProjection (q := q) (δ := δ) ≫ (SSet.opFunctor.map i ▷ Interval))
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hR : IsCartesianFibration (rightRelativeProjection (q := q) (δ := δ)))
    (hr : IsCartesianFibration r)
    (hPres : ∀ e, IsCartesianEdge (rightRelativeProjection (q := q) (δ := δ)) e →
      IsCartesianEdge r (e ≫ j))
    (hV : ∀ t : (Δ[0] : SSet.{u}) ⟶ S.op ⊗ Interval,
      categoricalEquivalences (MarkedSSet.strictVertexMap hj t)) :
    ComparesFiberCylinders w i (unopProjection r)
      ((doubleOppositeIso (LeftExtensionCylinder δ)).inv ≫
        SSet.opFunctor.map (oppositeCylinderMap w ≫ j)) := by
  intro s
  let z := oppositePoint (point s)
  let b := point (imageVertex i s)
  have hb : z ≫ SSet.opFunctor.map i = oppositePoint b := oppositePoint_imageVertex i s
  let pB := r ≫ fst B.op Interval
  let hP : IsPullback (pullback.fst pB (z ≫ SSet.opFunctor.map i))
      (pullback.snd pB (z ≫ SSet.opFunctor.map i)) pB (oppositePoint b) := by
    simpa only [← hb] using IsPullback.of_hasPullback pB (z ≫ SSet.opFunctor.map i)
  let jRight := oppositeCylinderMapAtSpatial w s ≫ MarkedSSet.spatialFiberMap hj z ≫ hP.isoPullback.hom
  have hRight : jRight ≫ pullback.fst pB (oppositePoint b) =
      SSet.opFunctor.map (cylinderIn w s) ≫ oppositeCylinderMap w ≫ j := by
    change (oppositeCylinderMapAtSpatial w s ≫ MarkedSSet.spatialFiberMap hj z ≫ hP.isoPullback.hom) ≫
      pullback.fst pB (oppositePoint b) = _
    rw [Category.assoc, Category.assoc, hP.isoPullback_hom_fst,
      MarkedSSet.spatialFiberMap_fst, ← Category.assoc, oppositeCylinderMapAtSpatial_fst, Category.assoc]
  have hCat : categoricalEquivalences jRight := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_oppositeCylinderMapAtSpatial w hp hq s)
    (categoricalEquivalences.comp_mem _ _
      (MarkedSSet.categoricalEquivalences_spatialFiberMap hj hR hr hPres hV z)
      (categoricalEquivalences.of_isIso _))
  let jₛ := (doubleOppositeIso (LeftExtensionCylinder (fiberMap w s))).inv ≫
    SSet.opFunctor.map jRight ≫ (unopProjectionSpatialFiberIso r b).hom
  refine ⟨jₛ, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_op_iff _).2 hCat)
      (categoricalEquivalences.of_isIso _)), ?_⟩
  change ((doubleOppositeIso (LeftExtensionCylinder (fiberMap w s))).inv ≫
    SSet.opFunctor.map jRight ≫ (unopProjectionSpatialFiberIso r b).hom) ≫
      pullback.fst (unopProjection r ≫ fst B Interval) b = _
  calc
    _ = (doubleOppositeIso (LeftExtensionCylinder (fiberMap w s))).inv ≫
        SSet.opFunctor.map (jRight ≫ pullback.fst pB (oppositePoint b)) := by
      rw [Category.assoc, Category.assoc, unopProjectionSpatialFiberIso_hom_fst,
        ← SSet.opFunctor.map_comp]
    _ = (doubleOppositeIso (LeftExtensionCylinder (fiberMap w s))).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (cylinderIn w s)) ≫
        SSet.opFunctor.map (oppositeCylinderMap w ≫ j) := by
      rw [hRight, SSet.opFunctor.map_comp]
    _ = _ := by
      rw [← Category.assoc]
      have hn : cylinderIn w s ≫ (doubleOppositeIso (LeftExtensionCylinder δ)).inv =
          (doubleOppositeIso (LeftExtensionCylinder (fiberMap w s))).inv ≫
            SSet.opFunctor.map (SSet.opFunctor.map (cylinderIn w s)) :=
        SSet.opEquivalence.counitIso.inv.naturality (cylinderIn w s)
      rw [← hn, Category.assoc]

/-- HTT Proposition 4.3.3.10. The given extension along a coCartesian-edge-preserving
map over a simplicial base is left Kan exactly on all of its literal vertex fibers. -/
public theorem _root_.HigherToposTheory.LeftExtension.isLeftKan_iff_strictFibers
    {D : SSet.{u}} [D.Quasicategory] {f₀ : X ⟶ D}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hδ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ δ))
    (α : LeftExtension δ f₀) :
    α.IsLeftKan ↔ ∀ s : S _⦋0⦌, (restrictExtension w s α).IsLeftKan := by
  let B := quasicategoryReplacement.obj S
  let i := quasicategoryReplacementUnit.app S
  have hi : innerAnodyneExtensions i := innerAnodyneExtensions_quasicategoryReplacementUnit S
  let : B.Quasicategory := inferInstance
  let : B.op.Quasicategory := quasicategory_op
  let : Interval.Quasicategory := quasicategory_stdSimplex 1
  let : (B.op ⊗ Interval).Quasicategory := quasicategory_tensor B.op Interval
  let R := rightRelativeProjection (q := q) (δ := δ)
  have hR : IsCartesianFibration R := isCartesianFibration_rightRelativeProjection w hp hq hδ
  let io := SSet.opFunctor.map i
  have hio : innerAnodyneExtensions (io ▷ Interval) :=
    innerAnodyneExtensions_whiskerInterval (innerAnodyneExtensions_op hi)
  obtain ⟨M, r, j, hj, hr, hCat, hPres, hV⟩ :=
    MarkedSSet.exists_cartesianFibration_extension_along_innerAnodyne R hR (io ▷ Interval) hio
  let : InnerFibration r := hr.1
  let : M.Quasicategory := quasicategory_of_innerFibration r
  let : M.op.Quasicategory := quasicategory_op
  let j' := (doubleOppositeIso (LeftExtensionCylinder δ)).inv ≫ SSet.opFunctor.map (oppositeCylinderMap w ≫ j)
  have h' : categoricalEquivalences j' := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) ((categoricalEquivalences_op_iff _).2
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_oppositeCylinderMap w hp hq) hCat))
  have ht : j' ≫ temporal (unopProjection r) = LeftExtensionCylinder.projection δ := by
    have hT : j ≫ r ≫ snd B.op Interval = R ≫ snd S.op Interval := by
      rw [← Category.assoc, hj, Category.assoc, whiskerRight_snd]
      rfl
    have hTime : (oppositeCylinderMap w ≫ j) ≫ r ≫ snd B.op Interval =
        SSet.opFunctor.map (LeftExtensionCylinder.projection δ) ≫ (stdSimplex.opIso ⦋1⦌).hom := by
      rw [Category.assoc, hT, oppositeCylinderMap_time]
    have hN : SSet.opFunctor.map (SSet.opFunctor.map (LeftExtensionCylinder.projection δ)) ≫
        (doubleOppositeIso Interval).hom = (doubleOppositeIso _).hom ≫ LeftExtensionCylinder.projection δ :=
      SSet.opEquivalence.counitIso.hom.naturality _
    change ((doubleOppositeIso (LeftExtensionCylinder δ)).inv ≫
      SSet.opFunctor.map (oppositeCylinderMap w ≫ j)) ≫ unopProjection r ≫ snd B Interval = _
    rw [unopProjection_snd, Category.assoc, ← SSet.opFunctor.map_comp_assoc,
      hTime, SSet.opFunctor.map_comp, Category.assoc, oppositeInterval_involutive, hN,
      Iso.inv_hom_id_assoc]
  exact fiberwise_of_cylinderComparison w i hi (unopProjection r) (isCocartesianFibration_unopProjection r hr)
    j' h' ht (comparesFiberCylinders_from_cartesianReplacement w i r j hj hp hq hR hr hPres hV) α


end
end HigherToposTheory.FiberwiseKanMap

end
