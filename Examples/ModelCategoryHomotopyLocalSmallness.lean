module

import HigherToposTheory.Chapter1.ModelCategoryHomotopyLocalSmallness

open CategoryTheory HomotopicalAlgebra HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Above the source hom universe, the construction of the localization
may use the source object universe. Its actual homs can still be shrunk
to the source hom universe. -/
example (X Y : (weakEquivalences C).Localization) :
    ∃ S : Type v, Nonempty ((X ⟶ Y) ≃ S) := by
  let : LocallySmall.{v} (weakEquivalences C).Localization :=
    locallySmall_of_modelCategoryLocalization (weakEquivalences C).Q
  exact ⟨Shrink (X ⟶ Y), ⟨equivShrink _⟩⟩

/-- For a morphism between bifibrant objects, the comparison uses its
actual localized image. -/
example {X Y : BifibrantObject C} (f : X ⟶ Y) :
    (bifibrantHomotopyCategoryEquivLocalization (weakEquivalences C).Q).functor.map
        (BifibrantObject.toHoCat.map f) ≫
      (bifibrantHomotopyCategoryEquivLocalizationIso (weakEquivalences C).Q).hom.app Y =
    (bifibrantHomotopyCategoryEquivLocalizationIso (weakEquivalences C).Q).hom.app X ≫
      (BifibrantObject.ι ⋙ (weakEquivalences C).Q).map f :=
  (bifibrantHomotopyCategoryEquivLocalizationIso (weakEquivalences C).Q).hom.naturality f
