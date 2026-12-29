module

import HigherToposTheory.Chapter5.RealizedCoherentBoundary

open SSet
open HigherToposTheory.RealizedCoherentBoundary
open scoped Simplicial Topology unitInterval

namespace RealizedCoherentBoundaryExamples

noncomputable section

private def lowerEndpoint : Cube.boundary (Fin 1) :=
  ⟨fun _ ↦ 0, ⟨0, Or.inl rfl⟩⟩

private def upperEndpoint : Cube.boundary (Fin 1) :=
  ⟨fun _ ↦ 1, ⟨0, Or.inr rfl⟩⟩

private def left := (boundaryHomeo.{0} 1).symm lowerEndpoint
private def right := (boundaryHomeo.{0} 1).symm upperEndpoint

private abbrev endpointMap :=
  (inclusion 1).map (boundaryVertex.{0} 1 0) (boundaryVertex 1 2)

-- The two points of the realized endpoint hom of ∂Δ[2] map to opposite
-- endpoints of the interval in the realized endpoint hom of Δ[2].
example :
    simplexHomeo 1 (toTop.map endpointMap left) 0 = 0 ∧
      simplexHomeo 1 (toTop.map endpointMap right) 0 = 1 := by
  constructor
  · have h := congrArg (fun p : I^(Fin 1) ↦ p 0) (boundaryHomeo_val 1 left)
    simpa [left, lowerEndpoint] using h.symm
  · have h := congrArg (fun p : I^(Fin 1) ↦ p 0) (boundaryHomeo_val 1 right)
    simpa [right, upperEndpoint] using h.symm

end

end RealizedCoherentBoundaryExamples
