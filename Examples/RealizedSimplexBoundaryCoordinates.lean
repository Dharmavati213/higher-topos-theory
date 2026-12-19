module

import HigherToposTheory.Chapter1.RealizedSimplexBoundaryCoordinates

open CategoryTheory Convexity HigherToposTheory.RealizedSimplexBoundaryCoordinates SSet Simplicial

namespace RealizedSimplexBoundaryCoordinatesExamples

noncomputable section

private def midpoint : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ 1 / 2
  nonneg := by
    intro i
    norm_num
  total := by norm_num [Finsupp.sum_fintype, Fin.sum_univ_two]

private def edgePoint : |(∂Δ[2] : SSet.{0})| :=
  toTop.map (boundary.ι (1 : Fin 3)) (⦋1⦌.toTopHomeo.symm midpoint)

private theorem edgePoint_coordinates :
    (boundaryHomeo 2 edgePoint).val = midpoint.map (1 : Fin 3).succAbove := by
  rw [boundaryHomeo_apply, edgePoint, ← toTop.map_comp_apply, boundary.ι_ι]
  change ⦋2⦌.toTopHomeo (toTop.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)))
      (⦋1⦌.toTopHomeo.{0}.symm midpoint)) = midpoint.map (SimplexCategory.δ (1 : Fin 3))
  rw [SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]

-- The actual coface omitting vertex 1 sends the interval midpoint to
-- barycentric coordinates (1/2, 0, 1/2).
example :
    let w := ⦋2⦌.toTopHomeo (toTop.map (boundary 2).ι edgePoint)
    w.weights 0 = 1 / 2 ∧ w.weights 1 = 0 ∧ w.weights 2 = 1 / 2 := by
  dsimp only
  rw [← boundaryHomeo_apply, edgePoint_coordinates]
  have h (j : Fin 2) :
      (midpoint.map (1 : Fin 3).succAbove).weights ((1 : Fin 3).succAbove j) = 1 / 2 := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
    rfl
  refine ⟨h 0, ?_, h 1⟩
  exact (StdSimplex.mem_range_map_iff _ _).1 ⟨midpoint, rfl⟩ 1 (by simp)

private def interior : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ 1 / 3
  nonneg := by
    intro i
    norm_num
  total := by norm_num [Finsupp.sum_fintype, Fin.sum_univ_three]

-- The equal-weight interior point does not come from the actual boundary.
example :
    ⦋2⦌.toTopHomeo.{0}.symm interior ∉ Set.range (toTop.map (boundary 2).ι) := by
  rw [range_boundary, Set.mem_preimage, Homeomorph.apply_symm_apply]
  rintro ⟨i, hi⟩
  norm_num [interior] at hi

-- The zero-simplex contributes no realized boundary point.
example : Set.range (toTop.map (boundary.{0} 0).ι) = ∅ := by
  rw [range_boundary, barycentricBoundary_zero, Set.preimage_empty]

end

end RealizedSimplexBoundaryCoordinatesExamples
