module

import HigherToposTheory

/-! The public diagram classes and their lifting criteria are available through the Book root. -/

open CategoryTheory HomotopicalAlgebra HigherToposTheory

example : List Lean.Name := [
  ``injectiveCofibrations, ``injectiveCofibrations_iff,
  ``projectiveFibrations, ``projectiveFibrations_iff,
  ``diagramWeakEquivalences, ``diagramWeakEquivalences_iff]

universe u v w z

example {J : Type u} [Category.{v} J] {A : Type w} [Category.{z} A] [ModelCategory A]
    (F : J ⥤ A) :
    injectiveFibrations J A (𝟙 F) ∧ projectiveCofibrations J A (𝟙 F) := by
  rw [injectiveFibrations_iff, projectiveCofibrations_iff]
  constructor
  · intro X Y i _ _
    infer_instance
  · intro X Y p _ _
    infer_instance
