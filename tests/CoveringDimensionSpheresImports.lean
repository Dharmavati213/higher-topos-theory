module

import HigherToposTheory.Chapter7.CoveringDimensionSpheres

/-!
Import regression test: the narrow import of `HigherToposTheory.Chapter7.CoveringDimensionSpheres`
exposes the sphere-extension predicate and the criterion for covering dimension. Run with
`lake env lean -DwarningAsError=true tests/CoveringDimensionSpheresImports.lean`.
-/

open HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.HasSphereExtensionProperty
  , ``HigherToposTheory.exists_shrink_iInter_eq_empty_of_hasSphereExtensionProperty
  , ``HigherToposTheory.HasSphereExtensionProperty.hasFiniteCoveringDimLE
  , ``HigherToposTheory.HasSphereExtensionProperty.hasCoveringDimLE
  , ``HigherToposTheory.not_hasFiniteCoveringDimLE_zero
  , ``HigherToposTheory.hasCoveringDimLE_one_unitInterval
  , ``HigherToposTheory.coveringDim_eq_of_hasCoveringDimLE
  , ``HigherToposTheory.coveringDim_unitInterval ]

/-- The predicate is exposed: it unfolds to the extension statement across the module boundary. -/
example {X : Type} [TopologicalSpace X] {n : ℕ} (h : HasSphereExtensionProperty X n)
    (A : Set X) (hA : IsClosed A)
    (f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hf : Continuous f) :
    ∃ g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Continuous g ∧ ∀ a : A, g a = f a := by
  unfold HasSphereExtensionProperty at h
  exact h A hA f hf
