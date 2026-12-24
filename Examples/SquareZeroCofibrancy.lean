module

import HigherToposTheory.Chapter3.EnrichedModel.SquareZeroCofibrancyCounterexample

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory
open HigherToposTheory.SquareZeroCofibrancy
open scoped HigherToposTheory.SquareZeroCofibrancy

-- The initial map to the object identifying the two points fails to be a cofibration
-- even though the tensor unit in this model is cofibrant.
example : IsCofibrant (𝟙_ Counterexample.{0}) ∧ ¬ Cofibration foldInitialMap.{0} := by
  obtain ⟨_, _, _, _, ⟨_, hUnit, _⟩, _⟩ := satisfiesAxioms_without_allObjectsCofibrant.{0}
  exact ⟨hUnit, foldInitialMap_not_cofibration⟩
