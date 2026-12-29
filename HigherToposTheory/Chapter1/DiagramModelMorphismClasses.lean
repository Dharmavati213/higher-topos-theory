module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic

/-!
# Injective and projective morphism classes of diagrams

[HTT Definition A.2.8.1, pp. 829–830](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=847).
The three pointwise classes use the evaluations at objects of the indexing category.
The other two classes use lifting properties in the functor category itself.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra

namespace HigherToposTheory

universe u v w z

variable (J : Type u) [Category.{v} J] (A : Type w) [Category.{z} A] [ModelCategory A]

/-- A natural transformation is an injective cofibration if each component is a cofibration. -/
def injectiveCofibrations : MorphismProperty (J ⥤ A) :=
  (cofibrations A).functorCategory J

/-- A natural transformation is a projective fibration if each component is a fibration. -/
def projectiveFibrations : MorphismProperty (J ⥤ A) :=
  (fibrations A).functorCategory J

/-- A weak equivalence between diagrams is a weak equivalence at every object. -/
def diagramWeakEquivalences : MorphismProperty (J ⥤ A) :=
  (weakEquivalences A).functorCategory J

/-- An injective fibration lifts on the right against each injective cofibration that is
a weak equivalence. -/
def injectiveFibrations : MorphismProperty (J ⥤ A) :=
  (injectiveCofibrations J A ⊓ diagramWeakEquivalences J A).rlp

/-- A projective cofibration lifts on the left against each projective fibration that is
a weak equivalence. -/
def projectiveCofibrations : MorphismProperty (J ⥤ A) :=
  (projectiveFibrations J A ⊓ diagramWeakEquivalences J A).llp

variable {J A} {F G : J ⥤ A} (f : F ⟶ G)

/-- Membership in the injective cofibrations is tested on components. -/
theorem injectiveCofibrations_iff :
    injectiveCofibrations J A f ↔ ∀ j : J, Cofibration (f.app j) := by
  simp only [injectiveCofibrations, MorphismProperty.functorCategory, cofibration_iff]

/-- Membership in the projective fibrations is tested on components. -/
theorem projectiveFibrations_iff :
    projectiveFibrations J A f ↔ ∀ j : J, Fibration (f.app j) := by
  simp only [projectiveFibrations, MorphismProperty.functorCategory, fibration_iff]

/-- Membership in the diagram weak equivalences is tested on components. -/
theorem diagramWeakEquivalences_iff :
    diagramWeakEquivalences J A f ↔ ∀ j : J, WeakEquivalence (f.app j) := by
  simp only [diagramWeakEquivalences, MorphismProperty.functorCategory, weakEquivalence_iff]

/-- Membership in the injective fibrations is tested on lifting squares of diagrams. -/
theorem injectiveFibrations_iff :
    injectiveFibrations J A f ↔ ∀ ⦃X Y : J ⥤ A⦄ (i : X ⟶ Y),
      injectiveCofibrations J A i → diagramWeakEquivalences J A i → HasLiftingProperty i f :=
  ⟨fun h ⦃_ _⦄ i hi hw ↦ h i ⟨hi, hw⟩, fun h ⦃_ _⦄ i hi ↦ h i hi.1 hi.2⟩

/-- Membership in the projective cofibrations is tested on lifting squares of diagrams. -/
theorem projectiveCofibrations_iff :
    projectiveCofibrations J A f ↔ ∀ ⦃X Y : J ⥤ A⦄ (p : X ⟶ Y),
      projectiveFibrations J A p → diagramWeakEquivalences J A p → HasLiftingProperty f p :=
  ⟨fun h ⦃_ _⦄ p hp hw ↦ h p ⟨hp, hw⟩, fun h ⦃_ _⦄ p hp ↦ h p hp.1 hp.2⟩

end HigherToposTheory
