module

import HigherToposTheory.Chapter7.SphereMapExtension

/-!
A `module` import of `HigherToposTheory.Chapter7.SphereMapExtension` exposes the extension
theorems for sphere maps and the radial projection to the unit sphere. The projection is exposed,
so its value unfolds by `rfl` downstream.
-/

open HigherToposTheory.SphereMapExtension Metric

example : List Lean.Name :=
  [``exists_extension_closedBall, ``exists_extension_realizedSimplex,
    ``exists_simplex_homeomorph_closedBall, ``exists_isOpen_extension, ``homotopic_of_ne_neg,
    ``segment_ne_zero, ``continuous_sphereNormalize]

-- The radial projection unfolds definitionally after a `module` import.
example (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    (sphereNormalize v hv : EuclideanSpace ℝ (Fin 2)) = ‖v‖⁻¹ • v :=
  rfl
