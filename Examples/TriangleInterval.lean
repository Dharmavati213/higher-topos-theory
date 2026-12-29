module
import HigherToposTheory.Chapter4.CategoricalIntervals

/-! The endpoints of the standard triangle form a categorical interval. -/

open HigherToposTheory SSet
open scoped Simplicial

universe u

example : IsCategoricalInterval (Δ[2] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 2) :=
  isCategoricalInterval_stdSimplex_endpoints 2
