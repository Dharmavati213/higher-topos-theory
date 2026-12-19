module

import HigherToposTheory.Chapter1.RealizedOpenCells
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

open CategoryTheory Convexity HigherToposTheory SSet
open scoped Simplicial

namespace RealizedOpenCellExamples

noncomputable section

private abbrev interval : SSet.{0} := Δ[1]

private def edge : interval.nonDegenerate 1 :=
  ⟨stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), by rw [stdSimplex.nonDegenerate_top_dim]; rfl⟩

private def endpoint : interval.nonDegenerate 0 :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ 1), by rw [nonDegenerate_zero]; trivial⟩

private def positiveCenter (n : ℕ) : PositiveBarycentric n :=
  ⟨StdSimplex.barycenter, fun j ↦ by
    rw [StdSimplex.weights_barycenter_apply, Fintype.card_fin]
    positivity⟩

/-- The chart on the realized interval sends its open-cell midpoint to the
actual barycenter of the standard geometric interval. -/
example :
    ⦋1⦌.toTopHomeo (realizationPoint edge.val (positiveCenter 1).val) =
      StdSimplex.barycenter := by
  rw [realizationPoint_stdSimplex]
  change (StdSimplex.barycenter : StdSimplex ℝ (Fin 2)).map
    (stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))).toOrderHom = _
  rw [Equiv.apply_symm_apply]
  exact StdSimplex.map_id _

/-- An interior point and the zero-dimensional cell at the first endpoint
remain distinct in ordinary geometric realization. -/
example :
    realizationPoint edge.val (positiveCenter 1).val ≠
      realizationPoint endpoint.val (positiveCenter 0).val := by
  intro h
  let a : Σ t : interval.N, PositiveBarycentric t.dim :=
    ⟨SSet.N.mk edge.val edge.property, positiveCenter 1⟩
  let b : Σ t : interval.N, PositiveBarycentric t.dim :=
    ⟨SSet.N.mk endpoint.val endpoint.property, positiveCenter 0⟩
  have e : a = b := (bijective_positive_realizationPoint interval).1 h
  exact Nat.one_ne_zero (congrArg (fun p ↦ p.1.dim) e)

end
end RealizedOpenCellExamples
