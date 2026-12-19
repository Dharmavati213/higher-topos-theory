module

import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open scoped Simplicial

private abbrev A := WalkingParallelPair
private abbrev a : A := WalkingParallelPair.zero
private abbrev b : A := WalkingParallelPair.one
private abbrev f : a ⟶ b := WalkingParallelPairHom.left

private abbrev raisedNerve := nerveAsSmallIso.{0, 0, 1} A

private theorem raisedEdge :
    raisedNerve.hom.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f)) =
    ComposableArrows.mk₁ ((AsSmall.up (C := A)).map f) :=
  ComposableArrows.ext₁ rfl rfl rfl

example : raisedNerve.inv.app (op ⦋1⦌)
    (ComposableArrows.mk₁ ((AsSmall.up (C := A)).map f)) =
    ULift.up (ComposableArrows.mk₁ f) := by
  rw [← raisedEdge]
  let s : (SSet.uliftFunctor.{1, 0}.obj (nerve A)).obj (op ⦋1⦌) :=
    ULift.up (ComposableArrows.mk₁ f)
  exact congrArg (fun k ↦ k.app (op ⦋1⦌) s) raisedNerve.hom_inv_id

example : (raisedNerve.hom.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f))).map' 0 1 ≠
    (AsSmall.up (C := A)).map WalkingParallelPairHom.right := by
  intro h
  have h' : WalkingParallelPairHom.left = WalkingParallelPairHom.right :=
    congrArg ULift.down h
  nomatch h'

example : (nerve (AsSmall.{1} A)).map (SimplexCategory.δ (0 : Fin 2)).op
    (raisedNerve.hom.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f))) =
    ComposableArrows.mk₀ ((AsSmall.up (C := A)).obj b) :=
  ComposableArrows.ext₀ rfl

private theorem mappedRaisedEdge :
    (nerveMap (asSmallLift.{0, 0, 1} walkingParallelPairOp)).app (op ⦋1⦌)
    (raisedNerve.hom.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f))) =
    ComposableArrows.mk₁ ((AsSmall.up (C := Aᵒᵖ)).map f.op) := by
  rw [raisedEdge, nerveMap_app_mk₁]
  change ComposableArrows.mk₁ ((AsSmall.up (C := Aᵒᵖ)).map (walkingParallelPairOp.map f)) = _
  rw [walkingParallelPairOp_left]

example : ((SSet.uliftFunctor.{1, 0}.map (nerveMap walkingParallelPairOp) ≫
    (nerveAsSmallIso.{0, 0, 1} Aᵒᵖ).hom).app (op ⦋1⦌))
    (ULift.up (ComposableArrows.mk₁ f)) =
    ComposableArrows.mk₁ ((AsSmall.up (C := Aᵒᵖ)).map f.op) := by
  rw [nerveAsSmallIso_naturality]
  exact mappedRaisedEdge

private abbrev trivialLeg : StructuredArrow a (𝟭 A) :=
  StructuredArrow.mk (Y := a) (𝟙 a)

private abbrev parallelLeg : StructuredArrow a (𝟭 A) :=
  StructuredArrow.mk (Y := b) f

private def commaArrow : trivialLeg ⟶ parallelLeg :=
  StructuredArrow.homMk f (by simp)

private noncomputable abbrev raisedComma := structuredArrowAsSmallEquiv.{0, 1} (𝟭 A) a

example : (raisedComma.functor.obj (AsSmall.up.obj parallelLeg)).hom =
    (AsSmall.up (C := A)).map f := by
  exact structuredArrowAsSmallEquiv_obj_hom (𝟭 A) a (AsSmall.up.obj parallelLeg)

example : (raisedComma.functor.map (AsSmall.up.map commaArrow)).right =
    (AsSmall.up (C := A)).map f :=
  structuredArrowAsSmallEquiv_map_right (𝟭 A) a (AsSmall.up.map commaArrow)
