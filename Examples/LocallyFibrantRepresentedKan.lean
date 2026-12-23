module

import HigherToposTheory.Chapter1.LocallyFibrantRepresentedKan
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# A genuine noncommuting cone/cocone variance regression

The same endomorphism of the constant Boolean diagram, applied to Boolean negation,
returns false by postcomposition and true by precomposition. This goes through
both enriched Kan transformations. It does not model every hypothesis of the remark.
-/

open CategoryTheory MonoidalCategory Opposite
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open scoped MonoidalClosed

namespace HigherToposTheory.Examples.LocallyFibrantRepresentedKan

noncomputable section

local instance : EnrichedCategory (Type 0) PUnit.{1} :=
  conicalPointEnrichment CartesianMonoidalCategory.isTerminalTensorUnit

private abbrev diagram :=
  conicalConstantDiagram (W := Type 0) (J := PUnit.{1}) (Bool : Type 0)

private def constantFalse : Bool ⟶ Bool := ↾fun _ ↦ false
private def negation : Bool ⟶ Bool := ↾Bool.not

/-- A nonidentity *original* map of diagrams; the same map is used as cone or cocone. -/
private def witness : diagram ⟶ diagram := homOfOrdinaryComponents
  (V := Type 0) (C := PUnit.{1}) (A := Type 0) (F := diagram) (G := diagram)
  (fun _ ↦ constantFalse) (by intro x y; rfl)

private theorem component_witness : component witness PUnit.unit = constantFalse := by
  unfold witness
  apply component_homOfOrdinaryComponents (V := Type 0) (C := PUnit.{1}) (A := Type 0)
    (F := diagram) (G := diagram)

private abbrev representedPost :=
  component (representedHomKanTransformation (f := conicalIndexToPoint (W := Type 0) (J := PUnit.{1}))
    (G := conicalPointDiagram (W := Type 0) (Bool : Type 0)) Bool witness) PUnit.unit

private abbrev representedPre :=
  component (representedHomKanTransformation
    (f := conicalIndexToPoint (W := Type 0) (J := (PUnit.{1})ᵒᵖ))
    (G := conicalPointDiagram (W := Type 0) (op (Bool : Type 0)))
    (op (Bool : Type 0)) (oppositeConicalCocone (P := diagram) (a := Bool) witness)) (op PUnit.unit)

private def atFalse (g : Bool ⟶ Bool) : Bool := g false

theorem representedVariance :
    atFalse (representedPost negation) = false ∧ atFalse (representedPre negation) = true := by
  unfold representedPost representedPre
  rw [representedConicalCone_leg (W := Type 0) (P := diagram) (a := Bool) witness Bool PUnit.unit,
    representedConicalCocone_leg (W := Type 0) (P := diagram) (a := Bool) witness Bool PUnit.unit,
    component_witness]
  exact ⟨rfl, rfl⟩

end
end HigherToposTheory.Examples.LocallyFibrantRepresentedKan