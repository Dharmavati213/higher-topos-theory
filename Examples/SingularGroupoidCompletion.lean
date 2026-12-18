module

import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory HigherToposTheory MonoidalClosed SSet Simplicial
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

namespace SingularGroupoidCompletionExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev twoPoints : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

-- Completion of the interval induces a homotopy equivalence into the
-- two-point discrete Kan complex, even though the unit is not categorical.
example : HasSimplicialHomotopyInverse ((pre (sSetTopAdj.unit.app interval)).app twoPoints) ∧
    ¬ SimplicialMap.IsCategoricalEquivalence (sSetTopAdj.unit.app interval) :=
  ⟨hasSimplicialHomotopyInverse_pre_singularRealizationUnit _ _,
    fun h ↦ not_kanComplex_stdSimplex_one
      ((isCategoricalEquivalence_singularRealizationUnit_iff interval).mp h)⟩

-- When the source is already Kan, this same unit is categorical.
example : SimplicialMap.IsCategoricalEquivalence (sSetTopAdj.unit.app twoPoints) :=
  (isCategoricalEquivalence_singularRealizationUnit_iff twoPoints).mpr (kanComplex_const Bool)

end SingularGroupoidCompletionExamples
