module

import HigherToposTheory.Chapter6.InfinityToposUniversalRealizations
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.PresheafGiraudColimits
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all Examples.InfinityToposCountableLimits

/-!
# Pulling back a moving geometric realization

In the presheaf ∞-topos on a point, realize the simplicial set `Idem`
degreewise as discrete spaces. There is only one vertex but there are two
edges. Regard the diagram as lying over its realization, and pull back
along a cone leg with distinct endpoints.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotentEnd)
open scoped Simplicial

namespace InfinityToposUniversalRealizationsExamples

noncomputable section

private abbrev X := InfinityToposCountableLimitsExamples.P
private abbrev J := (simplexCategoryNerve.{1}).op

private def degrees : nerve (AsSmall.{1} SimplexCategory)ᵒᵖ ⟶ nerve (Type 0) where
  app _ := ↾fun c ↦ c ⋙ AsSmall.down.op ⋙ (Idem : SSet.{0})
  naturality _ _ _ := rfl

private def diagram : J ⟶ X :=
  (nerveOpIso (AsSmall.{1} SimplexCategory)).inv ≫ degrees ≫ discreteSpaces ≫
    presheaves.pointIso.inv ≫ (uliftFunctorSelfIso _).inv

private def degree (n : ℕ) : J _⦋0⦌ :=
  (nerveOpIso (AsSmall.{1} SimplexCategory)).hom.app (op ⦋0⦌)
    (nerveEquiv.symm (op (AsSmall.up.obj ⦋n⦌)))

set_option backward.isDefEq.respectTransparency false in
private theorem moving : diagram.app (op ⦋0⦌) (degree 0) ≠ diagram.app (op ⦋0⦌) (degree 1) := by
  let eval := (uliftFunctorSelfIso _).hom ≫ presheaves.pointIso.{0}.hom
  have he (n : ℕ) : eval.app (op ⦋0⦌) (diagram.app (op ⦋0⦌) (degree n)) =
      spaces.ofKan (discreteKan ((Idem : SSet.{0}) _⦋n⦌)) := by
    let i := nerveOpIso (AsSmall.{1} SimplexCategory)
    change (i.hom ≫ diagram ≫ eval).app (op ⦋0⦌) (nerveEquiv.symm (op (AsSmall.up.obj ⦋n⦌))) = _
    simp only [diagram, eval, i, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact discreteSpaces_vertex ((Idem : SSet.{0}) _⦋n⦌)
  intro h
  have hk := congrArg spaces.vertexEquiv ((he 0).symm.trans ((congrArg (eval.app _) h).trans (he 1)))
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hk
  have ht : (Idem : SSet.{0}) _⦋0⦌ = (Idem : SSet.{0}) _⦋1⦌ :=
    congrArg (fun Y : KanCat.{0} ↦ Y.obj.obj (op ⦋0⦌)) hk
  have hs : Subsingleton ((Idem : SSet.{0}) _⦋0⦌) := ⟨fun _ _ ↦ ComposableArrows.ext₀ rfl⟩
  rw [ht] at hs
  have h' := hs.elim (idemChainE 1) (ComposableArrows.mk₁ (𝟙 (SingleObj.star _)))
  exact WalkingIdempotentEnd.noConfusion (congrArg (fun s : (Idem : SSet.{0}) _⦋1⦌ ↦
    (s.map' 0 1 : ULift.{0} WalkingIdempotentEnd).down) h')

/-- Both the base change and the simplicial diagram in the slice move. -/
theorem moving_realization :
    ∃ f : (Δ[1] : SSet.{1}) ⟶ X, edgeEndpointPoint f 0 ≠ edgeEndpointPoint f 1 ∧
      ∃ g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
          simplicialOvercategory (edgeEndpointPoint f 0),
        (slicePullbackCorrespondence f).IsAssociatedRight g ∧
        ∃ q : simplicialRightCone J ⟶ simplicialOvercategory (edgeEndpointPoint f 1),
          (simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) (degree 0) ≠
            (simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) (degree 1) ∧
          IsColimitDiagram q ∧ IsColimitDiagram (q ≫ g) := by
  let : FunctorToTypes.Small.{0} J :=
    small_of_countablySmall SimplicialCoskeleton.countablySmall_simplexCategoryNerve_op
  obtain ⟨c, hc, hcol⟩ := PresheafAmbient.admitsSmallColimits.{0, 1} Δ[0] diagram
  let y := simplicialJoinInr J Δ[0] ≫ c
  obtain ⟨a, ha⟩ : ∃ a, diagram.app (op ⦋0⦌) a ≠ SSet.yonedaEquiv y := by
    by_contra! h
    exact moving ((h _).trans (h _).symm)
  let f := SSet.yonedaEquiv.symm (joinConeLeg c a).edge
  have ht : edgeEndpointPoint f 1 = y := by
    rw [edgeEndpointPoint_one, Edge.δ_zero_yonedaEquiv_symm, Equiv.symm_apply_apply]
    rfl
  have hu := hasUniversalColimitsOfShape_iff_slicePullback.mp
    InfinityToposCountableLimitsExamples.point_topos.hasUniversalGeometricRealizations
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hu.1 f
  refine ⟨f, ?_, g, hg, ?_⟩
  · rw [ht, edgeEndpointPoint_zero, Edge.δ_one_yonedaEquiv_symm]
    intro h
    apply ha
    rw [← hc, ← h, Equiv.apply_symm_apply]
    rfl
  · let p := (simplicialOvercategoryHomEquiv (edgeEndpointPoint f 1) J).symm ⟨c, ht.symm⟩
    have hp : p ≫ simplicialOvercategoryProjection (edgeEndpointPoint f 1) = diagram := by
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      exact hc
    have hlim : ∃ v, IsInfinityColimit (p ≫ simplicialOvercategoryProjection (edgeEndpointPoint f 1)) v := by
      rw [hp]
      refine ⟨(simplicialUndercategoryVertexEquiv diagram).symm ⟨c, hc⟩, ?_⟩
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    obtain ⟨q, hq, hcol', _⟩ := exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp _ p hlim
    refine ⟨q, ?_, hcol', hu.2 f g hg q hcol'⟩
    change (simplicialJoinInl J Δ[0] ≫ q).app _ (degree 0) ≠
      (simplicialJoinInl J Δ[0] ≫ q).app _ (degree 1)
    rw [hq]
    intro h
    apply moving
    rw [← hp]
    exact congrArg ((simplicialOvercategoryProjection _).app _) h

end

end InfinityToposUniversalRealizationsExamples
