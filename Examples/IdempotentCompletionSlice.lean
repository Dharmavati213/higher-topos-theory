module

import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import all Examples.IdempotentCompleteSlices
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# A nonidentity edge in the slice of the walking retract

The diagram is the idempotent endomorphism of `X`. Its overcategory has a
vertex over `Y` outside the image of the pullback projection. The original
weak retraction lifts to this slice, with both pullback coordinates and the
degenerate long edge fixed.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

set_option maxHeartbeats 1200000

namespace HigherToposTheory.Examples.IdempotentCompletionSlice

open WalkingRetract

private abbrev property : ObjectProperty IdemPlus.{0}.HomotopyCategory :=
  fun a ↦ a = HomotopyCategory.mk (nerveVertex X)

private abbrev C := fullSubcategory IdemPlus.{0} property

private abbrev x : (C : SSet.{0}) _⦋0⦌ :=
  ⟨nerveVertex X, (mem_fullSubcategory_obj_zero property _).2 rfl⟩

private noncomputable def triangle : (Δ[2] : SSet.{0}) ⟶ IdemPlus.{0} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₂ i e)

private theorem triangle_value :
    SSet.yonedaEquiv triangle = ComposableArrows.mk₂ i e :=
  Equiv.apply_symm_apply _ _

private noncomputable def joined :
    simplicialJoin (Δ[0] : SSet.{0}) Δ[1] ⟶ IdemPlus.{0} :=
  (simplicialJoinStdIso 0 1).hom ≫ triangle

private noncomputable abbrev p : (Δ[1] : SSet.{0}) ⟶ IdemPlus.{0} :=
  simplicialJoinInr Δ[0] Δ[1] ≫ joined

private noncomputable abbrev q := simplicialOvercategoryProjection p

private noncomputable def yMap : (Δ[0] : SSet.{0}) ⟶ simplicialOvercategory p :=
  (simplicialOvercategoryHomEquiv p _).symm ⟨joined, rfl⟩

private noncomputable def y := SSet.yonedaEquiv yMap

private theorem p_edge : SSet.yonedaEquiv p = ComposableArrows.mk₁ e := by
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ ((simplicialJoinStdIso 0 1).hom ≫ triangle)) = _
  rw [← Category.assoc, simplicialJoinStdIso_inr]
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by
    ext j
    fin_cases j <;> rfl
  rw [h]
  change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ triangle) = _
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, triangle_value]
  rfl

example : SSet.yonedaEquiv p ≠ ComposableArrows.mk₁ (𝟙 X) := by
  rw [p_edge]
  intro h
  have he := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  change e = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X at he
  exact e_ne_id (by simpa only [Category.id_comp] using he)

private theorem y_base : q.app (op ⦋0⦌) y = nerveVertex Y := by
  rw [y, ← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv, yMap,
    Equiv.apply_symm_apply]
  change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ ((simplicialJoinStdIso 0 1).hom ≫ triangle)) = _
  rw [← Category.assoc, simplicialJoinStdIso_inl,
    ← SSet.yonedaEquiv_naturality, triangle_value]
  exact ComposableArrows.ext₀ rfl

private theorem Y_ne_X : (nerveVertex Y : IdemPlus.{0} _⦋0⦌) ≠ nerveVertex X :=
  fun h ↦ (by decide : Y ≠ X) (nerveEquiv.symm.injective h)

example : y ∉ Set.range ((pullback.fst q C.ι).app (op ⦋0⦌)) := by
  rintro ⟨z, hz⟩
  let v := (pullback.snd q C.ι).app (op ⦋0⦌) z
  have hv := (mem_fullSubcategory_obj_zero property v.val).1 v.property
  have h := congrArg (fun k : pullback q C.ι ⟶ IdemPlus.{0} ↦ k.app (op ⦋0⦌) z)
    (pullback.condition (f := q) (g := C.ι))
  change q.app (op ⦋0⦌) ((pullback.fst q C.ι).app (op ⦋0⦌) z) = v.val at h
  rw [hz, y_base] at h
  exact Y_ne_X (h.trans (congrArg HomotopyCategory.objEquiv hv))

example :
    ∃ (z : (pullback q C.ι) _⦋0⦌) (S : WeakRetractionDiagram (simplicialOvercategory p)),
      S ≫ q = Ret.{0}.ι ∧ S.objY = y ∧
      S.objX = (pullback.fst q C.ι).app (op ⦋0⦌) z ∧
      (pullback.snd q C.ι).app (op ⦋0⦌) z = x ∧
      (simplicialOvercategory p).δ (1 : Fin 3)
        (SSet.yonedaEquiv (retractSimplexToRet ≫ S)) =
        (simplicialOvercategory p).σ (0 : Fin 1) y := by
  obtain ⟨z, S, hq, hY, hX, hx⟩ :=
    exists_weakRetractionDiagram_overcategory_pullback C.ι p y x Ret.{0}.ι y_base.symm rfl
  refine ⟨z, S, hq, hY, hX, hx, ?_⟩
  have hw : (weakRetractionDiagramEquiv (simplicialOvercategory p) S).vertexY = S.objY := by
    change SSet.yonedaEquiv (retVertexY ≫ S) = _
    rw [retVertexY, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  rw [← weakRetractionDiagramEquiv_simplex,
    (weakRetractionDiagramEquiv (simplicialOvercategory p) S).longEdge_eq, hw, hY]

private theorem baseDensity (v : IdemPlus.{0} _⦋0⦌) :
    ∃ w : (C : SSet.{0}) _⦋0⦌,
      Nonempty (Retract (HomotopyCategory.mk v) (HomotopyCategory.mk (C.ι.app (op ⦋0⦌) w))) := by
  refine ⟨x, ?_⟩
  rcases eq_X_or_eq_Y (nerveEquiv v) with hv | hv
  · have he : v = nerveVertex X := nerveEquiv.injective (hv.trans (nerveEquiv_nerveVertex.{0,0} X).symm)
    subst v
    exact ⟨Retract.refl _⟩
  · have he : v = nerveVertex Y := nerveEquiv.injective (hv.trans (nerveEquiv_nerveVertex.{0,0} Y).symm)
    subst v
    exact ⟨WeakRetractionDiagram.retractInHomotopyCategory (Ret.{0}.ι : WeakRetractionDiagram IdemPlus.{0})⟩

example : SimplicialMap.IsFullyFaithful (pullback.fst q C.ι) ∧
    (∃ z : (pullback q C.ι) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y)
        (HomotopyCategory.mk ((pullback.fst q C.ι).app (op ⦋0⦌) z)))) := by
  obtain ⟨_, hF, hR⟩ := idempotentCompletion_simplicialOvercategory C.ι p
    (isFullyFaithful_fullSubcategory_ι property)
    HigherToposTheory.Examples.idemPlus_extend baseDensity
  exact ⟨hF, hR y⟩

end HigherToposTheory.Examples.IdempotentCompletionSlice
