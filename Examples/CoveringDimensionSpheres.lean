module

import HigherToposTheory.Chapter7.CoveringDimensionSpheres

/-!
# Examples for the sphere-extension criterion of covering dimension (toward HTT 7.2.3.7)

- Every discrete space has the extension property for `Sⁿ` for every `n` (send points off the
  closed set to a fixed point of the sphere), so discrete `ℕ` has covering dimension `≤ n` by
  `HasSphereExtensionProperty.hasCoveringDimLE`.
- Non-example: the unit interval does not have the extension property for `S⁰`. This follows from
  the criterion, since `[0, 1]` does not have covering dimension `≤ 0`; directly, the map
  `{0, 1} → S⁰` taking different values at the endpoints does not extend.
- The two-point discrete space `Bool` has covering dimension `0`, so preconnectedness cannot be
  dropped from `not_hasFiniteCoveringDimLE_zero`.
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

/-- The unit interval does not extend all maps from closed subsets to `S⁰`. -/
theorem not_hasSphereExtensionProperty_zero_unitInterval :
    ¬ HasSphereExtensionProperty unitInterval 0 := by
  have : Nontrivial unitInterval := ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  exact fun h ↦ not_hasFiniteCoveringDimLE_zero unitInterval h.hasFiniteCoveringDimLE

/-- `Bool` is a nontrivial `T₁` space of covering dimension `≤ 0`; it is not preconnected. -/
example : HasFiniteCoveringDimLE Bool 0 ∧ Nontrivial Bool ∧ T1Space Bool :=
  ⟨(hasSphereExtensionProperty_of_discrete Bool 0).hasFiniteCoveringDimLE, inferInstance,
    inferInstance⟩

/-- The bound `1` for the unit interval is attained: it is not of covering dimension `≤ 0`. -/
example : HasCoveringDimLE unitInterval 1 ∧ ¬ HasCoveringDimLE unitInterval 0 := by
  refine ⟨hasCoveringDimLE_one_unitInterval, fun h ↦ ?_⟩
  have h1 := coveringDim_unitInterval
  have h0 := (coveringDim_le_nat_iff unitInterval 0).2 h
  rw [h1] at h0
  exact absurd (WithBot.coe_le_coe.1 h0) (by decide)

end

end HigherToposTheory.Examples.CoveringDimensionSpheres
