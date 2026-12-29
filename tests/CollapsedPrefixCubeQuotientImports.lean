module

import HigherToposTheory

open HigherToposTheory.CollapsedPrefixCube

example : List Lean.Name := [
  ``weight_zero_eq_zero,
  ``weight_succ_eq_zero,
  ``toSimplex_eq_iff,
  ``toSimplex_surjective,
  ``toSimplex_mem_boundary_iff,
  ``quotientHomeomorph,
  ``boundaryQuotientHomeomorph,
  ``boundaryInclusion_square]

open Convexity

example {d : ℕ} (w : StdSimplex ℝ (Fin (d + 1))) :
    w ∈ simplexBoundary d ↔ ∃ i, w.weights i = 0 :=
  Iff.rfl
