module

import HigherToposTheory.Chapter1.SphereExtendsToBall

open Metric
open HigherToposTheory.SphereExtendsToBall
open scoped Topology

namespace SphereExtendsToBallExamples

noncomputable section

private abbrev line := EuclideanSpace ℝ (Fin 1)
private abbrev ball := closedBall (0 : line) 1
private abbrev sphere := Metric.sphere (0 : line) 1

private def coordinate : C(ball, ℝ) :=
  ⟨fun x ↦ x.val 0, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val⟩

private def sphereCoordinate : C(sphere, ℝ) := coordinate.comp (sphereInclusion 0)

private def negativePoint : sphere :=
  ⟨EuclideanSpace.single 0 (-1 : ℝ), mem_sphere_zero_iff_norm.mpr (by
    simp [EuclideanSpace.single, PiLp.norm_single])⟩

private def positivePoint : sphere :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by
    simp [EuclideanSpace.single, PiLp.norm_single])⟩

-- The coordinate on the zero-sphere is genuinely nonconstant, and the
-- extension produced from a nullhomotopy agrees at both prescribed points.
example : ∃ g : C(ball, ℝ),
    g.comp (sphereInclusion 0) = sphereCoordinate ∧
      g (sphereInclusion 0 negativePoint) = -1 ∧ g (sphereInclusion 0 positivePoint) = 1 := by
  have criterion := homotopic_const_iff_exists_extension 0 sphereCoordinate
  have null := criterion.2 ⟨coordinate, rfl⟩
  obtain ⟨g, hg⟩ := criterion.1 null
  refine ⟨g, hg, (DFunLike.congr_fun hg negativePoint).trans ?_,
    (DFunLike.congr_fun hg positivePoint).trans ?_⟩
  · change (sphereInclusion 0 negativePoint).val 0 = -1
    rw [sphereInclusion_val]
    simp [negativePoint, EuclideanSpace.single]
  · change (sphereInclusion 0 positivePoint).val 0 = 1
    rw [sphereInclusion_val]
    simp [positivePoint, EuclideanSpace.single]

end

end SphereExtendsToBallExamples
