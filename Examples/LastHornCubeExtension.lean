module

import HigherToposTheory.Chapter5.LastHornCubeExtension
import Mathlib.Tactic.NormNum

open HigherToposTheory.LastHornCubeExtension
open scoped Topology unitInterval

namespace LastHornCubeExtensionExamples

noncomputable section

private def midpoint : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem midpoint_ne_zero : midpoint ≠ 0 := by
  intro h
  have hval := congrArg Subtype.val h
  norm_num [midpoint] at hval

private theorem midpoint_ne_one : midpoint ≠ 1 := by
  intro h
  have hval := congrArg Subtype.val h
  norm_num [midpoint] at hval

private def upperMidpoint : I^(Fin 2) :=
  Fin.snoc (fun _ : Fin 1 ↦ midpoint) 1

private def coordinate : C(I^(Fin 1), I) :=
  ⟨fun x ↦ x 0, continuous_apply 0⟩

private theorem upperMidpoint_notMem : upperMidpoint ∉ cylinderWithLowerFace 1 := by
  rintro (⟨i, hi | hi⟩ | hlast)
  · exact midpoint_ne_zero (by simpa only [upperMidpoint, Fin.init_snoc] using hi)
  · exact midpoint_ne_one (by simpa only [upperMidpoint, Fin.init_snoc] using hi)
  · exact zero_ne_one (by simpa only [upperMidpoint, Fin.snoc_last] using hlast.symm)

-- The interval coordinate extends over the lower edge of the square.
-- Its interior midpoint on the opposite face is outside the union.
example :
    extend 1 coordinate (lowerFace 1 (fun _ ↦ midpoint)) = midpoint ∧
      upperMidpoint ∉ cylinderWithLowerFace 1 ∧
      (extend 1 coordinate).comp (cylinderInclusion 1) =
        (coordinate.comp (ContinuousMap.subtypeVal _)).comp (cylinderProjection 1) :=
  ⟨extend_lowerFace coordinate _, upperMidpoint_notMem, extend_comp_cylinderInclusion rfl⟩

end

end LastHornCubeExtensionExamples
