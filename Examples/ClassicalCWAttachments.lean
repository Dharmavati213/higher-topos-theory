module

import HigherToposTheory.Chapter1.ClassicalCWAttachments

open CategoryTheory Metric TopCat Topology HigherToposTheory
open scoped TopCat

namespace ClassicalCWAttachmentExamples

noncomputable section

private def pointDisk : (𝔻 0 : TopCat.{0}) :=
  ULift.up ⟨0, mem_closedBall_self zero_le_one⟩

private def cellAt (b : Bool) : (classicalCWAttachCells Bool 0).ι := ⟨b, Set.mem_univ b⟩

/-- The two zero-dimensional disks attach at two different points. -/
example :
    ((classicalCWAttachCells Bool 0).cell (cellAt false) pointDisk).val = false ∧
      ((classicalCWAttachCells Bool 0).cell (cellAt true) pointDisk).val = true := by
  constructor
  · exact (classicalCWAttachCells_cell_apply Bool 0 (cellAt false) pointDisk).trans (by rfl)
  · exact (classicalCWAttachCells_cell_apply Bool 0 (cellAt true) pointDisk).trans (by rfl)

private def endpoint : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 1

private theorem endpoint_mem_sphere : endpoint ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right, endpoint, PiLp.norm_single, norm_one]

/-- A positive-dimensional endpoint goes to the boundary in the maximum norm. -/
example : classicalCWDiskChart 1 endpoint ∈ Metric.sphere 0 1 := by
  rw [← classicalCWDiskChart_image_sphere]
  exact Set.mem_image_of_mem _ endpoint_mem_sphere

end
end ClassicalCWAttachmentExamples
