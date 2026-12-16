import HigherToposTheory.Chapter1.EnrichedFinality

open CategoryTheory Limits MonoidalCategory SSet Opposite HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

namespace EnrichedFinalityTests
noncomputable section

universe u v

-- For a simplicial set the definition quantifies over all objects of the actual hX.
example {X : SSet.{u}} (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ ∀ d : SimplicialMap.homotopyEnrichment X,
      Nonempty (IsTerminal (d ⟶[SimplicialGeometricHomotopyCategory.{u}]
        SimplicialMap.homotopyEnrichmentVertex X y)) :=
  Iff.rfl

-- Equivalently, the localized coherent hom from every original vertex is final in H.
example {X : SSet.{u}} (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ ∀ x : X _⦋0⦌, Nonempty (IsTerminal
      (toSimplicialGeometricHomotopyCategory.obj
        (realizedHom coherentRealization coherentRealizationObjectsIso x y))) :=
  SimplicialMap.isHFinal_iff toSimplicialGeometricHomotopyCategory y

-- The plain Mathlib localization at the same weak equivalences gives the same notion.
example {X : SSet.{u}} (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ ∀ x : X _⦋0⦌, Nonempty (IsTerminal
      (simplicialGeometricWeakEquivalences.Q.obj
        (realizedHom coherentRealization coherentRealizationObjectsIso x y))) :=
  SimplicialMap.isHFinal_iff simplicialGeometricWeakEquivalences.Q y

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

-- The enriched reading: every hom object into the object is isomorphic to the unit.
example {X : SSet.{u}} (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ ∀ d : SimplicialMap.homotopyEnrichment X,
      Nonempty ((d ⟶[SimplicialGeometricHomotopyCategory.{u}]
        SimplicialMap.homotopyEnrichmentVertex X y) ≅ 𝟙_ SimplicialGeometricHomotopyCategory.{u}) :=
  isEnrichedFinal_iff_nonempty_iso_unit isTerminalSimplicialGeometricUnit _

-- Weakly contractible coherent homs suffice.
example {X : SSet.{u}} (y : X _⦋0⦌)
    (h : ∀ x : X _⦋0⦌, simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from
        (realizedHom coherentRealization coherentRealizationObjectsIso x y))) :
    SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_of_weakEquivalence fun x ↦ ⟨_, h x⟩

-- The three input forms of the definition.
example (C : TopologicalCategory.{u, v}) (x : C) :
    TopologicalCategory.IsHFinal x ↔ ∀ d : geometricHomotopyEnrichment C,
      Nonempty (IsTerminal (d ⟶[GeometricHomotopyCategory.{u}] x)) :=
  Iff.rfl

example {C : Type v} [EnrichedCategory SSet.{u} C] (x : C) :
    IsHFinal x ↔ ∀ d : C,
      Nonempty (IsTerminal (toSimplicialGeometricHomotopyCategory.obj (d ⟶[SSet.{u}] x))) :=
  isHFinal_iff toSimplicialGeometricHomotopyCategory x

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

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.isTerminalLocalizedObj,
  ``HigherToposTheory.nonempty_isTerminal_localized_iff,
  ``HigherToposTheory.isTerminalSimplicialGeometricUnit,
  ``HigherToposTheory.isTerminalGeometricUnit,
  ``HigherToposTheory.isEnrichedFinal_iff_nonempty_iso_unit,
  ``HigherToposTheory.TopologicalCategory.isHFinal_of_weakEquivalence,
  ``HigherToposTheory.isHFinal_iff,
  ``HigherToposTheory.isHFinal_of_weakEquivalence,
  ``HigherToposTheory.IsHFinal.bijective_mapπ₀,
  ``HigherToposTheory.SimplicialMap.isHFinal_iff,
  ``HigherToposTheory.SimplicialMap.isHFinal_of_weakEquivalence,
  ``HigherToposTheory.SimplicialMap.IsHFinal.isTerminal_homotopyCategory,
  ``HigherToposTheory.SimplicialMap.isHFinal_iff_of_iso,
  ``HigherToposTheory.isTerminalEndpointHom,
  ``HigherToposTheory.isHFinal_stdSimplex_one,
  ``HigherToposTheory.not_isHFinal_stdSimplex_zero]
