module

import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Evaluation distinguishes parallel transformations

Take the two constant simplicial objects at the endpoints of the walking
parallel pair, raised to universe one. Evaluating the corresponding two
transformations on a simplex face recovers the two different parallel arrows.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

namespace OrdinarySimplicialObjectsExamples

private abbrev D := AsSmall.{1} WalkingParallelPair
private abbrev a : D := (AsSmall.up (C := WalkingParallelPair)).obj WalkingParallelPair.zero
private abbrev b : D := (AsSmall.up (C := WalkingParallelPair)).obj WalkingParallelPair.one

private abbrev left : a ⟶ b :=
  (AsSmall.up (C := WalkingParallelPair)).map WalkingParallelPairHom.left

private abbrev right : a ⟶ b :=
  (AsSmall.up (C := WalkingParallelPair)).map WalkingParallelPairHom.right

private abbrev constDiagram : D ⥤ SimplicialObject D := Functor.const SimplexCategoryᵒᵖ

private abbrev faceArrow :=
  (AsSmall.up (C := SimplexCategory)).op.map (SimplexCategory.δ (0 : Fin 2)).op

private abbrev liftedFace : (nerve (AsSmall.{1} SimplexCategory)).op.obj (op ⦋1⦌) :=
  (nerveOpIso (AsSmall.{1} SimplexCategory)).hom.app (op ⦋1⦌)
    (ComposableArrows.mk₁ faceArrow)

private noncomputable def evaluated (g : a ⟶ b) : (nerve D).obj (op ⦋1⦌) :=
  (MonoidalClosed.uncurry (ordinarySimplicialObjectNerveIso D).hom).app (op ⦋1⦌)
    (liftedFace, ComposableArrows.mk₁ (constDiagram.map g))

set_option backward.isDefEq.respectTransparency false in
private theorem evaluated_eq (g : a ⟶ b) : evaluated g = ComposableArrows.mk₁ g := by
  let e := nerveOpIso (AsSmall.{1} SimplexCategory)
  have h : e.inv.app (op ⦋1⦌) liftedFace = ComposableArrows.mk₁ faceArrow := by
    exact congrArg (fun k : nerve (AsSmall.{1} SimplexCategory)ᵒᵖ ⟶
        nerve (AsSmall.{1} SimplexCategory)ᵒᵖ =>
      k.app (op ⦋1⦌) (ComposableArrows.mk₁ faceArrow)) e.hom_inv_id
  have hp : (ComposableArrows.mk₁ faceArrow).prod' (ComposableArrows.mk₁ (constDiagram.map g)) =
      ComposableArrows.mk₁ (faceArrow, constDiagram.map g) :=
    ComposableArrows.ext₁ rfl rfl (by simp)
  rw [evaluated, uncurry_ordinarySimplicialObjectNerveIso]
  unfold simplexCategoryNerve at *
  simp only [NatTrans.comp_app, types_comp_apply]
  let t : (nerve (SimplicialObject D)).obj (op ⦋1⦌) := ComposableArrows.mk₁ (constDiagram.map g)
  have hw : (e.inv ▷ nerve (SimplicialObject D)).app (op ⦋1⦌) (liftedFace, t) =
      ⟨e.inv.app (op ⦋1⦌) liftedFace, t⟩ :=
    whiskerRight_app_apply e.inv (nerve (SimplicialObject D)) (liftedFace, t)
  change (nerveMap (ordinarySimplicialObjectEvaluation D)).app (op ⦋1⦌)
    ((nerveProdComparison _ _).app (op ⦋1⦌)
      ((e.inv ▷ nerve (SimplicialObject D)).app (op ⦋1⦌) (liftedFace, t))) = _
  rw [hw, nerveProdComparison_app]
  change (nerveMap (ordinarySimplicialObjectEvaluation D)).app (op ⦋1⦌)
    ((e.inv.app (op ⦋1⦌) liftedFace).prod' (ComposableArrows.mk₁ (constDiagram.map g))) = _
  rw [h, hp, nerveMap_app_mk₁, ordinarySimplicialObjectEvaluation_map]
  simp

example : evaluated left = ComposableArrows.mk₁ left :=
  evaluated_eq _

example : evaluated left ≠ evaluated right := by
  rw [evaluated_eq, evaluated_eq]
  intro h
  have hg : left = right := by
    rw [← Arrow.mk_inj]
    exact congrArg ComposableArrows.arrowEquiv h
  have h' : WalkingParallelPairHom.left = WalkingParallelPairHom.right :=
    congrArg ULift.down hg
  nomatch h'

end OrdinarySimplicialObjectsExamples
