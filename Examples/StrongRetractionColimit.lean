module

import HigherToposTheory.Chapter4.StrongRetractionColimit
import all LeanFormalizations.Quasicategories.WalkingIdempotent

/-!
# The nonidentity idempotent in the walking retract

In the nerve of the walking retract, both relative overcategory cones
are colimiting. The diagram uses the nonidentity idempotent on `X`. The
tested legs are the retraction at `Y` and the identity at `X`.
-/

open CategoryTheory SSet
open scoped CategoryTheory.Prod Simplicial
open HigherToposTheory
open LeanFormalizations.Quasicategories (Idem WalkingIdempotentEnd)

namespace HigherToposTheory.Examples

open WalkingRetract

private def idempotentEdge : (Δ[1] : SSet.{0}) ⟶ Idem :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (X₀ := SingleObj.star (ULift.{0} WalkingIdempotentEnd))
      (X₁ := SingleObj.star (ULift.{0} WalkingIdempotentEnd))
      (ULift.up WalkingIdempotentEnd.idempotent))

example :
    X ≠ Y ∧ e.{0} ≠ 𝟙 X ∧
      SSet.yonedaEquiv
        (idempotentEdge ≫ simplicialJoinInl Idem Δ[0] ≫ strongRetractionCone) =
        ComposableArrows.mk₁ e.{0} ∧
      SSet.yonedaEquiv (strongRetractionConeLeg.{0} ≫ strongRetractionCone) =
        ComposableArrows.mk₁ r.{0} ∧
      IsColimitDiagram (strongRetractionSliceCone Y ≫ 𝟙 (IdemPlus : SSet.{0})) := by
  refine ⟨X_ne_Y, e_ne_id, ?_, strongRetractionConeLeg_comp, ?_⟩
  · rw [strongRetractionCone_inl, idemToIdemPlus, SSet.yonedaEquiv_comp]
    let a := SingleObj.star (ULift.{0} WalkingIdempotentEnd)
    let f : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent
    let σ : (Idem : SSet.{0}) _⦋1⦌ := ComposableArrows.mk₁ f
    have hσ : SSet.yonedaEquiv idempotentEdge = σ :=
      (SSet.yonedaEquiv (X := Idem) (n := ⦋1⦌)).apply_symm_apply σ
    rw [hσ]
    exact (nerveMap_app_mk₁ idemInclusion f).trans
      (congrArg ComposableArrows.mk₁ idemInclusion_map_idempotent)
  · exact strongRetraction_isLeftKanExtension (𝟙 (IdemPlus : SSet.{0})) Y

private noncomputable def sliceXIdentityLeg : (Δ[1] : SSet.{0}) ⟶
    simplicialJoin (strongRetractionSlice X) Δ[0] :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (strongRetractionSliceXIdentity ×ₘ 𝟙 (Δ[0] : SSet.{0}))

example :
    SSet.yonedaEquiv (sliceXIdentityLeg ≫ strongRetractionSliceCone X) =
        ComposableArrows.mk₁ (𝟙 X) ∧
      simplicialJoinInr (strongRetractionSlice.{0} X) Δ[0] ≫ strongRetractionSliceCone X =
        nervePoint X ∧
      simplicialJoinInr (strongRetractionSlice.{0} Y) Δ[0] ≫ strongRetractionSliceCone Y =
        nervePoint Y ∧
      IsColimitDiagram (strongRetractionSliceCone X ≫ 𝟙 (IdemPlus : SSet.{0})) := by
  refine ⟨?_, strongRetractionSliceCone_inr X, strongRetractionSliceCone_inr Y,
    strongRetraction_isLeftKanExtension (𝟙 (IdemPlus : SSet.{0})) X⟩
  rw [sliceXIdentityLeg, Category.assoc, strongRetractionSliceCone_restrict_identity,
    SSet.comp_const]
  refine ComposableArrows.ext₁ rfl rfl ?_
  change 𝟙 X = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X
  simp

end HigherToposTheory.Examples
