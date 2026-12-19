module

import HigherToposTheory.Chapter3.FlatMarkingCartesianEquivalence
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace FlatMarkingCartesianEquivalenceExamples

private abbrev collapse := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})

-- The collapse is a weak homotopy equivalence. Its flat marking fails
-- the Cartesian-equivalence test over the point.
example : simplicialGeometricWeakEquivalences collapse.{u} ∧
    ¬ IsCartesianEquivalence (flatOverPointMap collapse.{u}) :=
  ⟨simplicialGeometricWeakEquivalences_stdSimplex _,
    fun h ↦ SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
      ((isCartesianEquivalence_flatOverPointMap_iff _).1 h)⟩

-- A proper inner horn inclusion passes the same test.
example : IsCartesianEquivalence (flatOverPointMap (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2])) :=
  (isCartesianEquivalence_flatOverPointMap_iff _).2
    SimplicialMap.isCategoricalEquivalence_horn_two_one

end FlatMarkingCartesianEquivalenceExamples
