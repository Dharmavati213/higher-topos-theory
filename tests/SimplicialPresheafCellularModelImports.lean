module

import HigherToposTheory.Chapter7.SimplicialPresheafCellularModel

/-!
Import and public-exposure check for `HigherToposTheory.Chapter7.SimplicialPresheafCellularModel`.
-/

open CategoryTheory Opposite SSet

namespace HigherToposTheory.Tests

def simplicialPresheafCellularModelExports : List Lean.Name :=
  [ ``HigherToposTheory.orderedSubSimplex,
    ``HigherToposTheory.mem_orderedSubSimplex_iff,
    ``HigherToposTheory.orderedSubSimplex_empty,
    ``HigherToposTheory.orderedSubSimplex_mono,
    ``HigherToposTheory.projectiveCofibrant_of_subConstantOrderedSimplex_of_boundaryCofib,
    ``HigherToposTheory.projectiveCofibrant_of_subConstantOrderedSimplex,
    ``HigherToposTheory.cellularTotalSpace,
    ``HigherToposTheory.cellularBirth,
    ``HigherToposTheory.cellularBirth_map_le,
    ``HigherToposTheory.cellularSubcomplex,
    ``HigherToposTheory.cellularPresheaf,
    ``HigherToposTheory.cellularPresheafTo,
    ``HigherToposTheory.trivialKanFibration_cellularPresheafTo,
    ``HigherToposTheory.diagramWeakEquivalence_cellularPresheafTo,
    ``HigherToposTheory.CellularOrderedSimplexModel,
    ``HigherToposTheory.CellularOrderedSimplexModel.isCofibrant,
    ``HigherToposTheory.CellularOrderedSimplexModel.homotopyIso,
    ``HigherToposTheory.exists_cellularOrderedSimplexModel,
    ``HigherToposTheory.exists_cellularOrderedSimplexModel_of_orderTop ]

-- Verify modern-`module` `@[expose]` definitional unfolding for `orderedSubSimplex`:

example {V : Type _} [LinearOrder V] (V₀ : Finset V) (n : SimplexCategoryᵒᵖ) :
    (HigherToposTheory.orderedSubSimplex V₀).obj n =
      { x | ∀ i, HigherToposTheory.orderedSimplexEquiv n.unop x i ∈ V₀ } :=
  rfl

end HigherToposTheory.Tests
