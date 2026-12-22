module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial

example : List Lean.Name := [
  ``FibrantCospanResolution.ofCospan,
  ``FibrantCospanResolution.comparison_fst,
  ``FibrantCospanResolution.comparison_snd,
  ``isHomotopyPullback_iff,
  ``isHomotopyPullback_iff_forall,
  ``isHomotopyPullback_of_isPullback,
  ``IsJoyalHomotopyPullback,
  ``isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback,
  ``isJoyalHomotopyPullback_iff_of_fibrantCospan]

example : True := by
  fail_if_success
    let M : ModelCategory SSet.{0} := inferInstance
  trivial

open scoped SSet.modelCategoryQuillen in
example : (letI := joyalModelCategory.{0}.categoryWithFibrations
    IsFibrant (Δ[1] : SSet.{0})) ∧
    ¬ IsFibrant (Δ[1] : SSet.{0}) := by
  refine ⟨(joyalModelCategory_isFibrant_iff _).2 (quasicategory_stdSimplex 1), ?_⟩
  exact not_kanComplex_stdSimplex_one
