module

import HigherToposTheory.Chapter5.LastHornPenultimateCoface

open SSet
open HigherToposTheory
open HigherToposTheory.LastHornPenultimateCoface
open scoped Simplicial Topology unitInterval

namespace LastHornPenultimateCofaceExamples

-- The new face of the last horn of Δ[3] contributes a point in the
-- interior of the lower edge, with final free coordinate zero.
example : ∃ x : |simplicialCube.{0} 1|,
    ((RealizedBooleanCube.homeo 2 (toTop.map (cubeMap 1) x) 0).val = 1 / 2) ∧
      RealizedBooleanCube.homeo 2 (toTop.map (cubeMap 1) x) 1 = 0 := by
  let y : I^(Fin 2) := fun i ↦ if i = 0 then ⟨1 / 2, by constructor <;> norm_num⟩ else 0
  have hy : y ∈ Set.ofPred (fun z : I^(Fin 2) ↦ z (Fin.last 1) = 0) := by
    change y (1 : Fin 2) = 0
    simp [y]
  rw [← cubeMap_realized_range.{0} 1] at hy
  obtain ⟨x, hx⟩ := hy
  refine ⟨x, ?_, ?_⟩
  · rw [show RealizedBooleanCube.homeo 2 (toTop.map (cubeMap 1) x) = y from hx]
    rfl
  · rw [show RealizedBooleanCube.homeo 2 (toTop.map (cubeMap 1) x) = y from hx]
    simp [y]

end LastHornPenultimateCofaceExamples
