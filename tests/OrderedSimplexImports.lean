module

import HigherToposTheory

open CategoryTheory Opposite HigherToposTheory

open scoped Simplicial

example : List Lean.Name := [
  ``orderedSimplex,
  ``orderedSimplexEquiv,
  ``orderedSimplexEquiv_isoNerve_hom_apply,
  ``SSet.yonedaEquiv_comp,
  ``SSet.yonedaEquiv_naturality]

example (x : (orderedSimplex ℤ).obj (op ⦋1⦌)) :
    orderedSimplexEquiv ⦋0⦌ ((orderedSimplex ℤ).map (SimplexCategory.δ 0).op x) 0 =
      orderedSimplexEquiv ⦋1⦌ x 1 := by
  rw [orderedSimplexEquiv_map]
  rfl
