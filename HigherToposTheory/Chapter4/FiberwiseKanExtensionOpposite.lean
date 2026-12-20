module

public import HigherToposTheory.Chapter4.GeneralLeftExtension
public import HigherToposTheory.Chapter2.CartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionRelativeCorrespondence
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionMarkedBase
import all HigherToposTheory.Chapter2.CartesianOvercategories

/-!
# Opposite comparison of relative cylinders

Opposition reverses the relative prism and compares the actual left-extension cylinders in every strict fiber.
-/

section

@[expose] public section

open CategoryTheory Limits SSet Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.FiberwiseKanMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev doubleOppositeIso (X : SSet.{u}) : X.op.op ≅ X :=
  SSet.opEquivalence.counitIso.app X

/-- Undo opposition on the horizontal simplex parameter and reverse the
interval coordinate by the original prism isomorphism. -/
def unopPrismIso (X : SSet.{u}) : (X.op ⊗ (Δ[1] : SSet.{u})).op ≅ X ⊗ Δ[1] :=
  LeftExtensionCylinder.oppositePrismIso X.op ≪≫
    tensorIso (doubleOppositeIso X) (Iso.refl _)

@[reassoc]
theorem unopPrismIso_fst (X : SSet.{u}) :
    (unopPrismIso X).hom ≫ fst X Δ[1] =
      SSet.opFunctor.map (fst X.op Δ[1]) ≫ (doubleOppositeIso X).hom := by
  simp [unopPrismIso, LeftExtensionCylinder.oppositePrismIso]

@[reassoc]
theorem unopPrismIso_snd (X : SSet.{u}) :
    (unopPrismIso X).hom ≫ snd X Δ[1] =
      SSet.opFunctor.map (snd X.op Δ[1]) ≫ (stdSimplex.opIso ⦋1⦌).hom := by
  simp [unopPrismIso, LeftExtensionCylinder.oppositePrismIso]

/-- Opposite transport from a Cartesian relative correspondence over the
opposite base to a coCartesian relative correspondence over the given base. -/
abbrev unopProjection {X M : SSet.{u}} (r : M ⟶ X.op ⊗ (Δ[1] : SSet.{u})) :
    M.op ⟶ X ⊗ (Δ[1] : SSet.{u}) :=
  SSet.opFunctor.map r ≫ (unopPrismIso X).hom

theorem isCocartesianFibration_unopProjection {X M : SSet.{u}}
    (r : M ⟶ X.op ⊗ (Δ[1] : SSet.{u})) (hr : IsCartesianFibration r) :
    IsCocartesianFibration (unopProjection r) := by
  exact (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_comp _ _
      ((cartesianFibrations_iff_op_cocartesianFibrations r).1 ((isCartesianFibration_iff_shared _).1 hr))
      (cocartesianFibrations_of_isIso _))

@[reassoc]
theorem unopProjection_fst {X M : SSet.{u}} (r : M ⟶ X.op ⊗ (Δ[1] : SSet.{u})) :
    unopProjection r ≫ fst X Δ[1] = SSet.opFunctor.map (r ≫ fst X.op Δ[1]) ≫
      (doubleOppositeIso X).hom := by
  rw [Category.assoc, unopPrismIso_fst, SSet.opFunctor.map_comp_assoc]

@[reassoc]
theorem unopProjection_snd {X M : SSet.{u}} (r : M ⟶ X.op ⊗ (Δ[1] : SSet.{u})) :
    unopProjection r ≫ snd X Δ[1] = SSet.opFunctor.map (r ≫ snd X.op Δ[1]) ≫
      (stdSimplex.opIso ⦋1⦌).hom := by
  rw [Category.assoc, unopPrismIso_snd, SSet.opFunctor.map_comp_assoc]

end
end HigherToposTheory.FiberwiseKanMap

end

section

@[expose] public section

open CategoryTheory Limits SSet Opposite MonoidalCategory
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace HigherToposTheory.FiberwiseKanMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev oppositePoint {S : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ S) : Δ[0] ⟶ S.op :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map z

private theorem isPullback_oppositeAtPoint {X S S' : SSet.{u}}
    (p : X ⟶ S) (z : (Δ[0] : SSet.{u}) ⟶ S) (e : S.op ≅ S')
    (z' : (Δ[0] : SSet.{u}) ⟶ S')
    (hz : SSet.opFunctor.map z ≫ e.hom = (stdSimplex.opIso ⦋0⦌).hom ≫ z') :
    IsPullback (SSet.opFunctor.map (pullback.fst p z))
      (SSet.opFunctor.map (pullback.snd p z) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (SSet.opFunctor.map p ≫ e.hom) z' := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact ((IsPullback.of_hasPullback p z).map SSet.opFunctor).of_iso
    (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) e (by simp) (by simp) (by simp) hz

theorem isPullback_oppositeSpatialFiber {X S : SSet.{u}}
    (p : X ⟶ S) (z : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (SSet.opFunctor.map (pullback.fst p z))
      (SSet.opFunctor.map (pullback.snd p z) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (SSet.opFunctor.map p) (oppositePoint z) := by
  simpa only [Iso.refl_hom, Category.comp_id] using
    isPullback_oppositeAtPoint p z (Iso.refl _) (oppositePoint z)
      (by simp only [Iso.refl_hom, Category.comp_id, oppositePoint, Iso.hom_inv_id_assoc])

/-- The opposite of the spatial fiber at an arbitrary point is the strict
pullback over the actual opposite point. -/
def oppositeSpatialFiberIso {X S : SSet.{u}} (p : X ⟶ S) (z : (Δ[0] : SSet.{u}) ⟶ S) :
    (pullback p z).op ≅ pullback (SSet.opFunctor.map p) (oppositePoint z) :=
  (isPullback_oppositeSpatialFiber p z).isoPullback

@[reassoc]
theorem oppositeSpatialFiberIso_hom_fst {X S : SSet.{u}} (p : X ⟶ S)
    (z : (Δ[0] : SSet.{u}) ⟶ S) :
    (oppositeSpatialFiberIso p z).hom ≫ pullback.fst _ _ =
      SSet.opFunctor.map (pullback.fst p z) :=
  (isPullback_oppositeSpatialFiber p z).isoPullback_hom_fst

@[reassoc]
theorem oppositeSpatialFiberIso_hom_snd {X S : SSet.{u}} (p : X ⟶ S)
    (z : (Δ[0] : SSet.{u}) ⟶ S) :
    (oppositeSpatialFiberIso p z).hom ≫ pullback.snd _ _ =
      SSet.opFunctor.map (pullback.snd p z) ≫ (stdSimplex.opIso ⦋0⦌).hom :=
  (isPullback_oppositeSpatialFiber p z).isoPullback_hom_snd

private theorem doubleOppositePoint {S : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ S) :
    SSet.opFunctor.map (oppositePoint z) ≫ (doubleOppositeIso S).hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ z := by
  rw [oppositePoint, SSet.opFunctor.map_comp, Category.assoc]
  exact (congrArg (SSet.opFunctor.map (stdSimplex.opIso ⦋0⦌).inv ≫ ·)
      (SSet.opEquivalence.counitIso.hom.naturality z)).trans (by
    rw [← Category.assoc]
    exact congrArg (· ≫ z) (stdSimplex.isTerminalObj₀.hom_ext _ _))

theorem isPullback_unopSpatialFiber {X S : SSet.{u}} (p : X ⟶ S.op)
    (z : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (SSet.opFunctor.map (pullback.fst p (oppositePoint z)))
      (SSet.opFunctor.map (pullback.snd p (oppositePoint z)) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (SSet.opFunctor.map p ≫ (doubleOppositeIso S).hom) z :=
  isPullback_oppositeAtPoint p (oppositePoint z) (doubleOppositeIso S) z (doubleOppositePoint z)

theorem isPullback_unopProjectionSpatialFiber {X S : SSet.{u}}
    (r : X ⟶ S.op ⊗ (Δ[1] : SSet.{u})) (z : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (SSet.opFunctor.map (pullback.fst (r ≫ fst _ _) (oppositePoint z)))
      (SSet.opFunctor.map (pullback.snd (r ≫ fst _ _) (oppositePoint z)) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (unopProjection r ≫ fst _ _) z := by
  rw [unopProjection_fst]
  exact isPullback_unopSpatialFiber (r ≫ fst _ _) z

def unopProjectionSpatialFiberIso {X S : SSet.{u}} (r : X ⟶ S.op ⊗ (Δ[1] : SSet.{u}))
    (z : (Δ[0] : SSet.{u}) ⟶ S) :
    (pullback (r ≫ fst _ _) (oppositePoint z)).op ≅ pullback (unopProjection r ≫ fst _ _) z :=
  (isPullback_unopProjectionSpatialFiber r z).isoPullback

@[reassoc]
theorem unopProjectionSpatialFiberIso_hom_fst {X S : SSet.{u}}
    (r : X ⟶ S.op ⊗ (Δ[1] : SSet.{u})) (z : (Δ[0] : SSet.{u}) ⟶ S) :
    (unopProjectionSpatialFiberIso r z).hom ≫ pullback.fst _ _ =
      SSet.opFunctor.map (pullback.fst (r ≫ fst _ _) (oppositePoint z)) :=
  (isPullback_unopProjectionSpatialFiber r z).isoPullback_hom_fst

end
end HigherToposTheory.FiberwiseKanMap

end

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
private abbrev Point := (Δ[0] : SSet.{u})

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {δ : X ⟶ Y} (w : δ ≫ q = p)

private abbrev oppositeArrow := SSet.opFunctor.map δ
private abbrev oppositeTarget := SSet.opFunctor.map q
private abbrev oppositeSource := SSet.opFunctor.map p

include w in
private theorem oppositeSquare : oppositeArrow (δ := δ) ≫ oppositeTarget (q := q) = oppositeSource (p := p) := by
  change SSet.opFunctor.map δ ≫ SSet.opFunctor.map q = SSet.opFunctor.map p
  rw [← SSet.opFunctor.map_comp, w]

private abbrev rightRelativeProjection :=
  relativeProjection (oppositeArrow (δ := δ)) (oppositeTarget (q := q))

include w in
private theorem isCartesianFibration_rightRelativeProjection (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q)
    (hδ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ δ)) :
    IsCartesianFibration (rightRelativeProjection (q := q) (δ := δ)) := by
  refine isCartesianFibration_relativeProjection _ _ _ (oppositeSquare w) hq hp ?_
  intro e he
  obtain ⟨e₀, hE⟩ := (opStdSimplexMap_bijective' ⦋1⦌ X).2 e
  have heq : opEdgeMap e₀ = e := hE
  rw [← heq, ← opEdgeMap_comp]
  have he₀ : IsCartesianEdge (SSet.opFunctor.map p) (opEdgeMap e₀) := heq.symm ▸ he
  exact hδ e₀ he₀

private def oppositeCylinderMap : (LeftExtensionCylinder δ).op ⟶
    (totalOver (oppositeArrow (δ := δ))).left :=
  (LeftExtensionCylinder.opIso δ).hom ≫ cylinderComparison _ _ _ (oppositeSquare w)

private theorem categoricalEquivalences_oppositeCylinderMap (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) : categoricalEquivalences (oppositeCylinderMap w) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_cylinderComparison_anyBase (oppositeSquare w) hq hp)

@[reassoc] private theorem oppositeCylinderMap_prism :
    SSet.opFunctor.map (LeftExtensionCylinder.prismIn δ) ≫ oppositeCylinderMap w =
      (LeftExtensionCylinder.oppositePrismIso X).hom ≫ (cylinderOver (SSet.opFunctor.map δ)).left := by
  have hPrism : (SimplicialSliceMappingCylinder.prismIn (LeftExtensionCylinder.oppositeSliceArrow δ)).left ≫
      cylinderComparison _ _ _ (oppositeSquare w) = (cylinderOver (SSet.opFunctor.map δ)).left :=
    cylinderComparison_prism _ _ _ _
  rw [oppositeCylinderMap, LeftExtensionCylinder.op_prismIn_opIso_assoc, hPrism]

@[reassoc] private theorem oppositeCylinderMap_target :
    SSet.opFunctor.map (LeftExtensionCylinder.targetIn δ) ≫ oppositeCylinderMap w = (sourceOver (SSet.opFunctor.map δ)).left := by
  rw [oppositeCylinderMap, LeftExtensionCylinder.op_targetIn_opIso_assoc]
  exact cylinderComparison_target _ _ _ _

private theorem oppositeFiberMap_comm (s : S _⦋0⦌) :
    SSet.opFunctor.map (fiberMap w s) ≫ (oppositeSpatialFiberIso q (point s)).hom =
      (oppositeSpatialFiberIso p (point s)).hom ≫
        (pulledArrow _ _ _ (oppositeSquare w) (oppositePoint (point s))).left := by
  let k := oppositePoint (point s)
  apply pullback.hom_ext
  · rw [Category.assoc, oppositeSpatialFiberIso_hom_fst, ← SSet.opFunctor.map_comp, fiberMap_fst,
      SSet.opFunctor.map_comp]
    have hF : (pulledArrow _ _ _ (oppositeSquare w) k).left ≫ pullback.fst (SSet.opFunctor.map q) k =
        pullback.fst (SSet.opFunctor.map p) k ≫ SSet.opFunctor.map δ := pullback.lift_fst _ _ _
    rw [Category.assoc, hF, oppositeSpatialFiberIso_hom_fst_assoc]
  · rw [Category.assoc, oppositeSpatialFiberIso_hom_snd,
      ← SSet.opFunctor.map_comp_assoc, show fiberMap w s ≫ pullback.snd q (point s) =
        pullback.snd p (point s) from pullback.lift_snd _ _ _]
    have hS : (pulledArrow _ _ _ (oppositeSquare w) k).left ≫ pullback.snd (SSet.opFunctor.map q) k =
        pullback.snd (SSet.opFunctor.map p) k := pullback.lift_snd _ _ _
    rw [Category.assoc, hS, oppositeSpatialFiberIso_hom_snd]

private abbrev fiberToRightCylinder (s : S _⦋0⦌) :=
  rightCylinderMap (LeftExtensionCylinder.oppositeSliceArrow (fiberMap w s))
    (pulledArrow _ _ _ (oppositeSquare w) (oppositePoint (point s)))
    (oppositeSpatialFiberIso p (point s)).hom (oppositeSpatialFiberIso q (point s)).hom
    (oppositeFiberMap_comm w s)

private def oppositeCylinderMapAt (s : S _⦋0⦌) : (LeftExtensionCylinder (fiberMap w s)).op ⟶
    pullback (relativeBase (oppositeArrow (δ := δ)) (oppositeTarget (q := q))) (oppositePoint (point s)) :=
  (LeftExtensionCylinder.opIso (fiberMap w s)).hom ≫ fiberToRightCylinder w s ≫
    rightCylinderToRelativeFiber _ _ _ (oppositeSquare w) (oppositePoint (point s))

private theorem categoricalEquivalences_oppositeCylinderMapAt (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) (s : S _⦋0⦌) : categoricalEquivalences (oppositeCylinderMapAt w s) := by
  let : Point.Quasicategory := quasicategory_stdSimplex 0
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_rightCylinderMap _ _ _ _ (oppositeFiberMap_comm w s)
        (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _))
      (categoricalEquivalences_rightCylinderToRelativeFiber _ _ _ (oppositeSquare w)
        (oppositePoint (point s)) hq hp))

private theorem oppositeCylinderMapAt_fst (s : S _⦋0⦌) :
    oppositeCylinderMapAt w s ≫ pullback.fst _ _ = SSet.opFunctor.map (cylinderIn w s) ≫ oppositeCylinderMap w := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  apply ((LeftExtensionCylinder.isPushout (fiberMap w s)).map SSet.opFunctor).hom_ext
  · simp only [oppositeCylinderMapAt, Category.assoc, LeftExtensionCylinder.op_prismIn_opIso_assoc,
      fiberToRightCylinder, rightCylinderMap_prism_assoc, rightCylinderToRelativeFiber_prism,
      ← SSet.opFunctor.map_comp_assoc, cylinderIn_prism, SSet.opFunctor.map_comp, oppositeCylinderMap_prism]
    rw [← comp_whiskerRight_assoc, oppositeSpatialFiberIso_hom_fst, oppositePrism_natural_assoc]
  · simp only [oppositeCylinderMapAt, Category.assoc, LeftExtensionCylinder.op_targetIn_opIso_assoc,
      fiberToRightCylinder, rightCylinderMap_target_assoc, rightCylinderToRelativeFiber_target,
      oppositeSpatialFiberIso_hom_fst_assoc, ← SSet.opFunctor.map_comp_assoc, cylinderIn_target,
      SSet.opFunctor.map_comp, oppositeCylinderMap_target]

private def oppositeCylinderMapAtSpatial (s : S _⦋0⦌) : (LeftExtensionCylinder (fiberMap w s)).op ⟶
    MarkedSSet.spatialFiber (rightRelativeProjection (q := q) (δ := δ)) (oppositePoint (point s)) :=
  oppositeCylinderMapAt w s ≫ (show IsPullback (pullback.fst _ _) (pullback.snd _ _)
      (rightRelativeProjection (q := q) (δ := δ) ≫ fst _ _) (oppositePoint (point s)) from by
    have hr : rightRelativeProjection (q := q) (δ := δ) ≫ fst S.op Interval =
        relativeBase (oppositeArrow (δ := δ)) (oppositeTarget (q := q)) := lift_fst _ _
    rw [hr]
    exact IsPullback.of_hasPullback _ _).isoPullback.hom

private theorem categoricalEquivalences_oppositeCylinderMapAtSpatial (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) (s : S _⦋0⦌) :
    categoricalEquivalences (oppositeCylinderMapAtSpatial w s) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_oppositeCylinderMapAt w hp hq s)
    (categoricalEquivalences.of_isIso _)

private theorem oppositeCylinderMapAtSpatial_fst (s : S _⦋0⦌) :
    oppositeCylinderMapAtSpatial w s ≫ MarkedSSet.spatialFiberIn _ _ =
      SSet.opFunctor.map (cylinderIn w s) ≫ oppositeCylinderMap w := by
  rw [oppositeCylinderMapAtSpatial, Category.assoc, IsPullback.isoPullback_hom_fst, oppositeCylinderMapAt_fst]


end
end HigherToposTheory.FiberwiseKanMap

end
