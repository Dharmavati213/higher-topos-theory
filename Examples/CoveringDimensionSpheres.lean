module

import HigherToposTheory.Chapter7.CoveringDimensionSpheres

/-!
# Examples for the sphere-extension criterion of covering dimension (toward HTT 7.2.3.7)

- Every discrete space has the extension property for `Sⁿ` for every `n` (send points off the
  closed set to a fixed point of the sphere), so discrete `ℕ` has covering dimension `≤ n` by
  `HasSphereExtensionProperty.hasCoveringDimLE`.
-/

open Set HigherToposTheory

namespace HigherToposTheory.Examples.CoveringDimensionSpheres

noncomputable section

/-- A point of the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`: the first basis vector. -/
def spherePoint (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Discrete spaces have the extension property for every sphere. -/
theorem hasSphereExtensionProperty_of_discrete (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] (n : ℕ) : HasSphereExtensionProperty X n := by
  classical
  intro A _ f _
  refine ⟨fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else spherePoint n,
    continuous_of_discreteTopology, fun a ↦ ?_⟩
  simp only [Subtype.coe_prop, ↓reduceDIte]

/-- Discrete `ℕ` (paracompact Hausdorff) has covering dimension `≤ 3` by the sphere criterion. -/
example : HasCoveringDimLE ℕ 3 :=
  (hasSphereExtensionProperty_of_discrete ℕ 3).hasCoveringDimLE

/-- The finite-cover form only needs normality. -/
example : HasFiniteCoveringDimLE Bool 0 :=
  (hasSphereExtensionProperty_of_discrete Bool 0).hasFiniteCoveringDimLE

end

end HigherToposTheory.Examples.CoveringDimensionSpheres
