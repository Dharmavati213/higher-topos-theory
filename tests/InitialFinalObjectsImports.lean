import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
Import checks for HTT Remark 1.2.12.6, Example 1.2.12.7 and Remark 1.2.12.8.
See `Examples/InitialFinalObjects.lean` for witnesses.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace InitialFinalObjectsImportTests

/-! Remark 1.2.12.6. -/

example (V : Type v) [Category V] [MonoidalCategory V] {C : Type u} [EnrichedCategory V C]
    (c : C) : IsEnrichedInitial V c ↔ ∀ d : C, Nonempty (IsTerminal (c ⟶[V] d)) :=
  Iff.rfl

example {X : SSet.{u}} (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ ∀ y : X _⦋0⦌, Nonempty (IsTerminal
      (toSimplicialGeometricHomotopyCategory.obj
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHom
          coherentRealization coherentRealizationObjectsIso x y))) :=
  SimplicialMap.isHInitial_iff toSimplicialGeometricHomotopyCategory x

/-! Example 1.2.12.7. -/

-- Every boundary of dimension at least three extends into a nerve.
example {C : Type u} [Category.{v} C] (f : (∂Δ[3] : SSet.{max u v}) ⟶ nerve C) :
    ∃ g : Δ[3] ⟶ nerve C, ∂Δ[3].ι ≫ g = f :=
  exists_extension_boundary_nerve 2 le_rfl f

/-! Remark 1.2.12.8. -/

end InitialFinalObjectsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isEnrichedInitial_iff_isEnrichedFinal_op,
  ``HigherToposTheory.SimplicialMap.IsHInitial.isInitial_homotopyCategory,
  ``HigherToposTheory.SimplicialMap.isHInitial_iff_of_iso,
  ``HigherToposTheory.isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection,
  ``HigherToposTheory.isInitial_iff_trivialKanFibrations_leftMappingSpace,
  ``HigherToposTheory.isFinal_nerve_iff_nonempty_isTerminal,
  ``HigherToposTheory.isInitial_nerve_iff_nonempty_isInitial,
  ``HigherToposTheory.SimplicialMap.IsHFinal.nonempty_isTerminal_nerve,
  ``HigherToposTheory.SimplicialMap.IsHInitial.nonempty_isInitial_nerve,
  ``HigherToposTheory.SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal,
  ``HigherToposTheory.SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial,
  ``HigherToposTheory.SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_rightMappingComparison,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions]
