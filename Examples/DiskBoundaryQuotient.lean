module

import HigherToposTheory.Chapter1.DiskBoundaryQuotient

open Metric
open HigherToposTheory.DiskBoundaryQuotient

namespace DiskBoundaryQuotientExamples

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 1)
private def axis : E := EuclideanSpace.single 0 1
private def left : Boundary 1 := ⟨-axis, by simp [axis]⟩
private def right : Boundary 1 := ⟨axis, by simp [axis]⟩
private def center : Disk 1 := ⟨0, by simp⟩

-- The two endpoints of the disk are identified, with a different image for the center.
example :
    collapse 0 (boundaryInclusion 1 left) = collapse 0 (boundaryInclusion 1 right) ∧
      collapse 0 center ≠ collapse 0 (boundaryInclusion 1 right) := by
  refine ⟨(collapse_eq_iff 0 _ _).2 (Or.inr ⟨left.property, right.property⟩), ?_⟩
  intro h
  have hzero : ‖(center : E)‖ = 0 := by simp [center]
  rcases (collapse_eq_iff 0 _ _).1 h with he | ⟨hc, _⟩
  · have hr := congrArg (fun x : Disk 1 ↦ ‖(x : E)‖) he
    have hone : ‖(boundaryInclusion 1 right : E)‖ = 1 := mem_sphere_zero_iff_norm.1 right.property
    exact zero_ne_one (hzero.symm.trans (hr.trans hone))
  · exact zero_ne_one (hzero.symm.trans (mem_sphere_zero_iff_norm.1 hc))

private def radius : C(Disk 1, ℝ) :=
  ⟨fun x ↦ ‖(x : E)‖, continuous_subtype_val.norm⟩

-- The radius descends, with its values at the center and the collapsed boundary intact.
example : ∃ g : C(Boundary 2, ℝ), g.comp (collapse 0) = radius ∧
    g (collapse 0 center) = 0 ∧ g (collapse 0 (boundaryInclusion 1 right)) = 1 := by
  obtain ⟨g, hg, _⟩ := (existsUnique_factor_through_collapse 0 radius).2 (fun x y ↦
    (mem_sphere_zero_iff_norm.1 x.property).trans (mem_sphere_zero_iff_norm.1 y.property).symm)
  refine ⟨g, hg, ?_, ?_⟩
  · simpa [radius, center] using DFunLike.congr_fun hg center
  · exact (DFunLike.congr_fun hg (boundaryInclusion 1 right)).trans
      (mem_sphere_zero_iff_norm.1 right.property)

end

end DiskBoundaryQuotientExamples
