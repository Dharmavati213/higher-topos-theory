module

import HigherToposTheory.Chapter1.OrdinaryPresentability
import Mathlib.CategoryTheory.Presentable.Type

/-! The source's fixed small set presents the two-element type in universe one,
and its presentation contains a stage point mapping to the chosen true element. -/

open CategoryTheory CategoryTheory.Limits HigherToposTheory

example : ∃ (P : ObjectProperty (Type 1)) (_ : ObjectProperty.Small.{1} P),
    (∀ X : Type 1, ∃ (J : Type 1) (_ : SmallCategory J), P.colimitsOfShape J X) ∧
    ∃ (J : Type 1) (_ : SmallCategory J) (p : P.ColimitOfShape J (ULift.{1} Bool))
      (j : J) (x : p.diag.obj j), p.ι.app j x = ULift.up true := by
  have h := (isOrdinaryPresentable_iff_isLocallyPresentable.{1} (Type 1)).2 inferInstance
  obtain ⟨P, hP, hgen⟩ := h.colimitGenerators
  obtain ⟨J, _, ⟨p⟩⟩ := hgen (ULift.{1} Bool)
  obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit p.isColimit (ULift.up true)
  exact ⟨P, hP, hgen, J, inferInstance, p, j, x, hx⟩
