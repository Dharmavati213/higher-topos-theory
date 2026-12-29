module

import HigherToposTheory.Chapter1.DiskHomotopyExtension
import Mathlib.Analysis.Normed.Module.RCLike.Real

open Metric HigherToposTheory
open scoped unitInterval

namespace DiskHomotopyExtensionExamples

noncomputable section

private abbrev D := ↥(closedBall (0 : ℝ) 1)
private abbrev S := ↥(sphere (0 : ℝ) 1)

private def initial : C(D, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private def movingBoundary : C(I × S, ℝ) :=
  ⟨fun p ↦ (p.2 : ℝ) + (p.1 : ℝ), by fun_prop⟩

private def left : S := ⟨-1, by simp⟩
private def right : S := ⟨1, by simp⟩

-- The prescribed boundary translates by one while the initial disk map is the inclusion.
example : ∃ g : C(I × D, ℝ),
    (∀ x, g (0, x) = (x : ℝ)) ∧
      g (1, ⟨left.1, sphere_subset_closedBall left.2⟩) = 0 ∧
      g (1, ⟨right.1, sphere_subset_closedBall right.2⟩) = 2 := by
  obtain ⟨g, h₀, hS⟩ := closedBall_sphere_homotopyExtension initial movingBoundary (by
    intro x
    simp [initial, movingBoundary])
  refine ⟨g, h₀, ?_, ?_⟩
  · rw [hS]
    norm_num [movingBoundary, left]
  · rw [hS]
    norm_num [movingBoundary, right]

end

end DiskHomotopyExtensionExamples
