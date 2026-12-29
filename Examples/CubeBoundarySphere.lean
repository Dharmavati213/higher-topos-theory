module

import HigherToposTheory.Chapter1.CubeBoundarySphere

open HigherToposTheory.CubeBoundarySphere
open scoped Topology unitInterval

namespace CubeBoundarySphereExamples

private def lowerEndpoint : Cube.boundary (Fin 1) :=
  ⟨fun _ ↦ 0, ⟨0, Or.inl rfl⟩⟩

private def upperEndpoint : Cube.boundary (Fin 1) :=
  ⟨fun _ ↦ 1, ⟨0, Or.inr rfl⟩⟩

-- At n = 0 the restriction compares both distinct interval endpoints with
-- the corresponding points of the Euclidean sphere in dimension one.
noncomputable example :
    (cubeBoundaryToSphere 0 lowerEndpoint).val ≠ (cubeBoundaryToSphere 0 upperEndpoint).val ∧
      (cubeBoundaryToSphere 0 lowerEndpoint).val = (cubeToBall 0 lowerEndpoint.val).val ∧
      (cubeBoundaryToSphere 0 upperEndpoint).val = (cubeToBall 0 upperEndpoint.val).val := by
  refine ⟨?_, cubeBoundaryToSphere_val 0 lowerEndpoint, cubeBoundaryToSphere_val 0 upperEndpoint⟩
  intro h
  have e := (cubeBoundaryToSphere 0).injective (Subtype.ext h)
  have coord := congrArg (fun p : Cube.boundary (Fin 1) ↦ (p.val 0).val) e
  change (0 : ℝ) = 1 at coord
  exact zero_ne_one coord

end CubeBoundarySphereExamples
