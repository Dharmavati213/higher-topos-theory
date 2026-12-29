module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences

import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Transferring extensions of maps into quasicategories

In the positive-dimensional case of
[HTT Proposition 3.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175),
the extension problem is pulled back along a categorical equivalence of pairs.
For the Joyal model structure the strict extension step of Proposition A.2.3.1
follows from the existing coherent-isomorphism lifting theorem.
-/

public section

open CategoryTheory MonoidalClosed SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

/-- A commutative square with categorical equivalences on the vertical sides
transfers existence of strict extensions into a quasicategory. The lower
horizontal map must be a monomorphism for the direction that adjusts an
extension up to isomorphism to agree with the prescribed map. -/
theorem exists_extension_iff_of_categoricalEquivalences
    {A B C D Q : SSet.{u}} [Q.Quasicategory]
    {i : A ⟶ B} {j : C ⟶ D} [Mono j] {a : A ⟶ C} {b : B ⟶ D}
    (sq : CommSq i a b j) (ha : categoricalEquivalences a)
    (hb : categoricalEquivalences b) (f : C ⟶ Q) :
    (∃ g : D ⟶ Q, j ≫ g = f) ↔ (∃ g : B ⟶ Q, i ≫ g = a ≫ f) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨b ≫ g, by rw [← Category.assoc i, sq.w, Category.assoc]⟩
  · rintro ⟨h, hh⟩
    obtain ⟨z, hz⟩ := (hb Q).surjective (functionSpaceIsoClass h)
    obtain ⟨g, rfl⟩ := functionSpaceIsoClass_surjective D Q z
    rw [pre_functionSpaceIsoClass] at hz
    apply exists_extension_of_functionSpaceIsoClass_eq j g f
    apply (ha Q).injective
    simp only [pre_functionSpaceIsoClass]
    rw [← hh, ← Category.assoc a, ← sq.w, Category.assoc]
    simpa only [pre_functionSpaceIsoClass] using
      congrArg ((hoFunctor ⋙ isomorphismClasses).map ((pre i).app Q)) hz

end HigherToposTheory
