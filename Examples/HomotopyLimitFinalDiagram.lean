module

import HigherToposTheory.Chapter1.HomotopyLimitFinalDiagram
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Presentable.Type

/-!
The walking arrow ends at the second vertex. Its structure map exchanges
the two booleans, so the supplied cone has different legs at the two vertices.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheoryExamples

noncomputable section

private abbrev Sets := Type

private local instance : ModelCategory Sets := trivialModelStructure Sets

private local instance : IsFibrant (Bool : Sets) :=
  trivialModelStructure_fibration Sets (terminal.from Bool)

private def flip : Bool ⟶ Bool := ↾Bool.not

private local instance : IsIso flip :=
  (isIso_iff_bijective flip).2
    ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [flip],
      fun b ↦ ⟨!b, by cases b <;> rfl⟩⟩

private abbrev diagram : Fin 2 ⥤ Sets := ComposableArrows.mk₁ flip

private abbrev initialZero : IsInitial (0 : Fin 2) := Fin.isInitialZero 2

private abbrev terminalOne : IsTerminal (1 : Fin 2) := Fin.isTerminalLast 1

private def originalMap : Fin 2 ⟶ limit diagram :=
  ↾finTwoEquiv ≫ limit.lift diagram (coneOfDiagramInitial initialZero diagram)

private theorem originalMap_π (j : Fin 2) :
    originalMap ≫ limit.π diagram j = ↾finTwoEquiv ≫ diagram.map (initialZero.to j) := by
  simp [originalMap, coneOfDiagramInitial]

private theorem legs (j : Fin 2) : WeakEquivalence (originalMap ≫ limit.π diagram j) := by
  rw [originalMap_π]
  have : IsIso (↾finTwoEquiv : Fin 2 ⟶ Bool) := (isIso_iff_bijective _).2 finTwoEquiv.bijective
  have : IsIso (diagram.map (initialZero.to j)) := by
    fin_cases j
    · exact IsIso.id (Bool : Sets)
    · exact inferInstanceAs (IsIso flip)
  infer_instance

private def replacementMap : diagram.obj (1 : Fin 2) ⟶ (Bool : Sets) := 𝟙 Bool

private local instance : WeakEquivalence replacementMap :=
  (trivialModelStructure_weakEquivalence_iff Sets _).2 (IsIso.id (Bool : Sets))

/-- The original legs send `0` to different values. The replacement
comparison projects to the moved value at the final vertex. -/
example :
    let c := (limit.cone diagram).extend originalMap
    let R := injectiveFibrantReplacementOfIsTerminal terminalOne c legs replacementMap
    (diagram.map (terminalOne.from 0)) false = true ∧
    (originalMap ≫ limit.π diagram 0) 0 = false ∧
    (originalMap ≫ limit.π diagram 1) 0 = true ∧
    (R.comparison c ≫ limit.π R.diagram 1) (0 : Fin 2) = true ∧
    IsHomotopyLimit c := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [originalMap_π]
    rfl
  · rw [originalMap_π]
    rfl
  · rw [injectiveFibrantReplacementOfIsTerminal_comparison_π]
    change (originalMap ≫ limit.π diagram 1) 0 = true
    rw [originalMap_π]
    rfl
  · exact isHomotopyLimit_limitMap_of_isTerminal terminalOne originalMap legs

end

end HigherToposTheoryExamples
