module

import HigherToposTheory.Chapter5.PresentableProducts
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.AccessibleDiagramCategories

/-!
# Examples: small products of presentable quasicategories

The factors vary with the index: the `n`-th factor is the quasicategory of presheaves of spaces
on the standard simplex `Δ[n]`. Products indexed by `Bool` mix different presentable
quasicategories, and the empty product is presentable.
-/

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

noncomputable section

/-- The factors of the moving family: presheaves of spaces on `Δ[n]`. -/
abbrev simplexPresheaves (n : ℕ) : SSet.{1} := printedPresheaves (Δ[n] : SSet.{0})

/-- An infinite product of pairwise different presentable quasicategories is presentable. -/
example : IsPresentableQuasicategory.{0, 1} (∏ᶜ simplexPresheaves) :=
  isPresentableQuasicategory_pi fun n ↦ isPresentableQuasicategory_printedPresheaves Δ[n]

/-- A small diagram in the moving product has a colimit, and each projection of the colimit cone
is a colimit in the corresponding factor. -/
example {K : SSet.{1}} [FunctorToTypes.Small.{0} K] (p : K ⟶ ∏ᶜ simplexPresheaves) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ simplexPresheaves,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ n, IsColimitDiagram (c ≫ Pi.π simplexPresheaves n) :=
  exists_colimitDiagram_pi_of_smallIndex p fun n ↦
    (isPresentableQuasicategory_printedPresheaves Δ[n]).2 (p ≫ Pi.π simplexPresheaves n)

/-- Spaces times presheaves on `Δ[1]`, as a product indexed by `Bool`. -/
abbrev spacesOrPresheaves (b : Bool) : SSet.{1} :=
  if b then spaces.{0} else printedPresheaves (Δ[1] : SSet.{0})

/-- A product of two different presentable quasicategories is presentable. -/
example : IsPresentableQuasicategory.{0, 1} (∏ᶜ spacesOrPresheaves) :=
  isPresentableQuasicategory_pi fun b ↦ by
    cases b
    · exact isPresentableQuasicategory_printedPresheaves _
    · exact isPresentableQuasicategory_spaces

/-- The empty product, the point, is presentable. -/
example (C : PEmpty.{1} → SSet.{1}) : IsPresentableQuasicategory.{0, 1} (∏ᶜ C) :=
  isPresentableQuasicategory_pi fun a ↦ a.elim

/-- Each factor is accessible in the literal `Ind_κ` sense of Definition 5.4.2.1. -/
theorem isIndAccessible_simplexPresheaves (n : ℕ) : IsIndAccessible.{0} (simplexPresheaves n) := by
  obtain ⟨-, κ, hκ⟩ := (isPresentableQuasicategory_printedPresheaves (Δ[n] : SSet.{0})).1
  exact ⟨κ, hκ.1.isRegular, hκ.exists_categoricalEquivalence_indObjects⟩

/-- The moving product, with accessibility in the literal `Ind_κ` sense of Definition 5.4.2.1. -/
example : IsIndAccessible.{0} (∏ᶜ simplexPresheaves) ∧
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (∏ᶜ simplexPresheaves) :=
  IsIndAccessible.pi_admitsSmallColimits isIndAccessible_simplexPresheaves fun n ↦
    (isPresentableQuasicategory_printedPresheaves Δ[n]).2
