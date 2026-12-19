module

import HigherToposTheory.Chapter4.StrongRetractionColimit
import all LeanFormalizations.Quasicategories.WalkingIdempotent

/-!
# The nonidentity idempotent in the walking retract

In the nerve of the walking retract, the source overcategory cone at
`Y` is colimiting. The diagram uses the nonidentity idempotent on `X`,
and the comparison sends the cone leg to the actual map `r : X ⟶ Y`.
-/

open CategoryTheory SSet
open scoped Simplicial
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
      IsColimitDiagram (strongRetractionSliceYCone ≫ 𝟙 (IdemPlus : SSet.{0})) := by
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
  · exact isColimitDiagram_strongRetractionSliceYCone _

end HigherToposTheory.Examples
