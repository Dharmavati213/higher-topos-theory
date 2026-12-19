module

import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory CartesianMonoidalCategory HigherToposTheory MonoidalCategory SSet
open scoped Simplicial

namespace AdjunctionTriangleComponentsExamples

private abbrev point := (Δ[0] : SSet.{0})
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev x : point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private noncomputable def intervalHomotopy :
    Homotopy (stdSimplex.δ (1 : Fin 2) : point ⟶ interval) (stdSimplex.δ (0 : Fin 2)) :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (snd point interval)
    ((SSet.ι₀_snd point).trans stdSimplex.δ_one_eq_const.symm)
    ((SSet.ι₁_snd point).trans stdSimplex.δ_zero_eq_const.symm)

-- Evaluating the interval projection yields the nondegenerate edge of the interval.
example :
    (Edge.ofSimplicialObjectHomotopy intervalHomotopy.toSimplicialObjectHomotopy x).edge =
      SSet.yonedaEquiv (𝟙 interval) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Equiv.symm_apply_apply]
  exact vertexEvaluation_snd x

private abbrev triangle := (Δ[2] : SSet.{0})
private abbrev vertex (i : Fin 3) : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def edge₀₁ : Edge (vertex 0) (vertex 1) :=
  Edge.mk (stdSimplex.edge 2 0 1 (by decide)) (by decide) (by decide)

private def edge₁₂ : Edge (vertex 1) (vertex 2) :=
  Edge.mk (stdSimplex.edge 2 1 2 (by decide)) (by decide) (by decide)

private def edge₀₂ : Edge (vertex 0) (vertex 2) :=
  Edge.mk (stdSimplex.edge 2 0 2 (by decide)) (by decide) (by decide)

-- The reversed standard triangle has the reversed short sides in reversed order.
example : Nonempty (Edge.CompStruct (opEdge edge₁₂) (opEdge edge₀₁) (opEdge edge₀₂)) := by
  refine ⟨opCompStruct (vertexEvaluation_compStruct x (snd point triangle) ?_ ?_ ?_)⟩
  all_goals
    rw [vertexEvaluation_whiskerLeft, vertexEvaluation_snd, Category.comp_id]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    decide

end AdjunctionTriangleComponentsExamples
