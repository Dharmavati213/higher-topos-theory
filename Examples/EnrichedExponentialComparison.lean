module

import HigherToposTheory.Chapter1.EnrichedExponentialComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! Evaluation in simplicial degree one sends a family parameterized by
the walking arrow to the corresponding family of functions on edges. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial MonoidalClosed

namespace EnrichedExponentialComparisonExamples

noncomputable section

private abbrev interval : SSet.{0} := Δ[1]
private abbrev takeEdges : SSet.{0} ⥤ Type :=
  (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋1⦌)
private abbrev takeVertices : SSet.{0} ⥤ Type :=
  (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)

local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf _

local instance : takeEdges.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
local instance : takeVertices.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private def family : interval ⟶ (ihom interval).obj interval :=
  curry (snd interval interval)

/-- The family ignores its input and returns its parameter, also on edges. -/
example :
    uncurry (takeEdges.map family ≫ (enrichedFunctorOfExpComparison takeEdges).map interval interval) =
      snd (takeEdges.obj interval) (takeEdges.obj interval) := by
  change uncurry (takeEdges.map family ≫ enrichedExpComparison takeEdges interval interval) = _
  rw [uncurry_map_enrichedExpComparison, family, uncurry_curry, Functor.Monoidal.μ_snd]

private def firstVertex : takeEdges ⟶ takeVertices where
  app X := X.map (SimplexCategory.δ (1 : Fin 2)).op
  naturality _ _ f := (f.naturality (SimplexCategory.δ (1 : Fin 2)).op).symm

/-- Restricting the output to its first vertex agrees with restricting the
input to its first vertex and evaluating there. -/
example :
    enrichedExpComparison takeEdges interval interval ≫
        (ihom (takeEdges.obj interval)).map (firstVertex.app interval) =
      firstVertex.app ((ihom interval).obj interval) ≫
        enrichedExpComparison takeVertices interval interval ≫
          (pre (firstVertex.app interval)).app (takeVertices.obj interval) :=
  enrichedExpComparison_naturality firstVertex interval interval

end
end EnrichedExponentialComparisonExamples
