module

import HigherToposTheory.Chapter4.FixedTargetSliceComparison

open CategoryTheory CategoryTheory.Limits SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private def firstVertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)

private def lastVertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)

/-- The identity edge of the walking arrow, regarded as a vertex of its join slice. -/
private def joinSliceVertex : (Δ[0] : SSet.{0}) ⟶ simplicialOvercategory lastVertex :=
  (simplicialOvercategoryHomEquiv lastVertex Δ[0]).symm
    ⟨(simplicialJoinStdIso 0 0).hom, simplicialJoinStdIso_inr 0 0⟩

/-- The actual comparison retains both distinct endpoints of the edge. -/
example :
    (joinSliceVertex ≫ overcategoryToFixedTargetArrowFiber lastVertex ≫
      pullback.fst (arrowEndpoint (Δ[1] : SSet.{0}) 1) lastVertex ≫ arrowEndpoint Δ[1] 0 =
        firstVertex) ∧
    (joinSliceVertex ≫ overcategoryToFixedTargetArrowFiber lastVertex ≫
      pullback.fst (arrowEndpoint (Δ[1] : SSet.{0}) 1) lastVertex ≫ arrowEndpoint Δ[1] 1 =
        lastVertex) ∧ firstVertex ≠ lastVertex := by
  constructor
  · rw [overcategoryToFixedTargetArrowFiber_source, simplicialOvercategoryProjection_homEquiv,
      joinSliceVertex, Equiv.apply_symm_apply]
    exact simplicialJoinStdIso_inl 0 0
  constructor
  · let point := joinSliceVertex ≫ overcategoryToFixedTargetArrowFiber lastVertex
    change point ≫ pullback.fst (arrowEndpoint Δ[1] 1) lastVertex ≫ arrowEndpoint Δ[1] 1 = _
    rw [pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (point ≫ pullback.snd (arrowEndpoint Δ[1] 1) lastVertex)
        (𝟙 _), Category.id_comp]
  · intro h
    have hv := congrArg (fun a : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
      (a.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) 0) h
    exact (by decide : (0 : Fin 2) ≠ 1) hv

end

end HigherToposTheory.Examples
