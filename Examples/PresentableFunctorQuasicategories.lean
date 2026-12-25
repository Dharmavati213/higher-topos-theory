module

import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# Examples: presentable functor quasicategories

The diagram shape is the nerve of the natural numbers. It is small but infinite, so it is not
covered by the finite-poset case of HTT Proposition 5.3.5.15.
-/

open CategoryTheory MonoidalClosed HigherToposTheory
open scoped Simplicial

noncomputable section

private theorem small_nerve_nat :
    FunctorToTypes.Small.{0} (nerve (ULift.{1} ℕ)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{0} (ComposableArrows (ULift.{1} ℕ) n)
    apply small_of_injective (f := fun (x : ComposableArrows (ULift.{1} ℕ) n)
      (i : Fin (n + 1)) ↦ (x.obj i).down)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)

/-- Sequences of spaces form a presentable quasicategory. -/
example : IsPresentableQuasicategory.{0, 1} ((ihom (nerve (ULift.{1} ℕ))).obj spaces.{0}) :=
  have := small_nerve_nat
  isPresentableQuasicategory_spaces.functorQuasicategory

/-- Presheaves of spaces on a small quasicategory `A`, indexed by sequences, form a presentable
quasicategory. -/
example (A : SSet.{0}) :
    IsPresentableQuasicategory.{0, 1}
      ((ihom (nerve (ULift.{1} ℕ))).obj (printedPresheaves A)) :=
  have := small_nerve_nat
  (isPresentableQuasicategory_printedPresheaves A).functorQuasicategory

/-- Accessibility alone already passes to sequences, with an explicit rank. -/
example : ∃ τ : Cardinal.{0}, Cardinal.aleph0 < τ ∧
    IsKappaAccessibleQuasicategory.{1, 0, 0} ((ihom (nerve (ULift.{1} ℕ))).obj spaces.{0}) τ := by
  have := small_nerve_nat
  obtain ⟨-, κ, hκ⟩ := isPresentableQuasicategory_spaces.{0}.1
  obtain ⟨τ, hlt, -, hτ⟩ := hκ.exists_functorQuasicategory (K := nerve (ULift.{1} ℕ))
  exact ⟨τ, lt_of_le_of_lt (Cardinal.IsRegular.aleph0_le hκ.1.isRegular) hlt, hτ⟩
