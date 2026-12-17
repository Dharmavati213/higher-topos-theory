import HigherToposTheory.Chapter1.EnrichedFinality

open CategoryTheory Limits MonoidalCategory SSet Opposite HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

namespace EnrichedFinalityTests
noncomputable section

universe u v

-- The final objects of H: the point, the unit and every standard simplex.
example : IsTerminal (toSimplicialGeometricHomotopyCategory.{u}.obj Δ[0]) :=
  isTerminalLocalizedPoint

example : IsTerminal (𝟙_ SimplicialGeometricHomotopyCategory.{u}) :=
  isTerminalSimplicialGeometricUnit

example (n : SimplexCategory) :
    IsTerminal (toSimplicialGeometricHomotopyCategory.{u}.obj (stdSimplex.obj n)) :=
  isTerminalLocalizedObjOfHom toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences stdSimplex.isTerminalObj₀
    (stdSimplex.isTerminalObj₀.from _) (simplicialGeometricWeakEquivalences_stdSimplex _)

-- The Δ[1] witness: the final vertex is the target of the nondegenerate edge.
example : SimplicialMap.IsHFinal (stdSimplex.obj₀Equiv.{u}.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :=
  isHFinal_stdSimplex_one

example : ¬ SimplicialMap.IsHFinal (stdSimplex.obj₀Equiv.{u}.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :=
  not_isHFinal_stdSimplex_zero

-- So finality is not invariant under passing to the opposite orientation of an edge.
example : ¬ ∀ y : (Δ[1] : SSet.{u}) _⦋0⦌, SimplicialMap.IsHFinal y :=
  fun h ↦ not_isHFinal_stdSimplex_zero (h _)

-- The final vertex of Δ[1] is terminal in the ordinary homotopy category.
example : Nonempty (IsTerminal
    (HomotopyCategory.mk (stdSimplex.obj₀Equiv.{u}.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌))) :=
  isHFinal_stdSimplex_one.isTerminal_homotopyCategory

end
end EnrichedFinalityTests
