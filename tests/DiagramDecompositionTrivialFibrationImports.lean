module

import HigherToposTheory.Chapter4.DiagramDecompositionTrivialFibration

/-!
Narrow-import witnesses for the second assertion of HTT Proposition 4.2.3.4. Run with
`lake env lean -DwarningAsError=true tests/DiagramDecompositionTrivialFibrationImports.lean` after
building the Book.

The module alone supplies the subset `(K ⋆ Δ[m]) ∪ (K_F ⋆ ∂Δ[m])`, its correspondence with
`K′_{X₀}`, the lifting step and the two forms of the proposition. This file is itself a module,
so it sees only what the module exports. The examples check that the subset and the comparison
on the concrete join still unfold across the module boundary.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial CategoryTheory.Prod

universe u

namespace DiagramDecompositionTrivialFibrationImportTests

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (m : ℕ) (F : I ⥤ Over K)

example : simplexJoinBoundary m F =
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (prefixInclusion F ×ₘ 𝟙 Δ[m])) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (decompositionSSet F) ×ₘ (SSet.boundary m).ι)) :=
  rfl

example : concreteJoinComparisonJoin m F =
    inv (concreteJoinComparison (decompositionSSet F) Δ[m]) ≫ joinComparison m F :=
  rfl

end

end DiagramDecompositionTrivialFibrationImportTests

example : List Lean.Name := [
  ``HigherToposTheory.hasLiftingProperty_restrict_of_extend,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinInr_comp_inv,
  ``HigherToposTheory.DiagramDecomposition.app_mixed_restrict_inl,
  ``HigherToposTheory.DiagramDecomposition.app_mixed_restrict_inr,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinComparisonJoin,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinInl_comparisonJoin,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinInr_comparisonJoin,
  ``HigherToposTheory.DiagramDecomposition.mem_decompositionSubcomplex_joinBoundary_iff,
  ``HigherToposTheory.DiagramDecomposition.simplexJoinBoundary,
  ``HigherToposTheory.DiagramDecomposition.map_boundary_joinComparison,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinComparisonJoin_mixed,
  ``HigherToposTheory.DiagramDecomposition.range_simplexJoinBoundary_le,
  ``HigherToposTheory.DiagramDecomposition.range_joinBoundary_le,
  ``HigherToposTheory.DiagramDecomposition.hasLiftingProperty_decompositionRestrict,
  ``HigherToposTheory.DiagramDecomposition.trivialKanFibrations_decompositionRestrict,
  ``HigherToposTheory.DiagramDecomposition.trivialKanFibrations_decompositionRestrict_of_isHInitial,
  ``HigherToposTheory.DiagramDecomposition.extension_and_trivialKanFibrations,
  ``HigherToposTheory.DiagramDecomposition.extension_and_trivialKanFibrations_of_isHInitial]
