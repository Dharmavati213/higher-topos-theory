module

public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

/-!
# Fibrancy in the Joyal model structure

[HTT Theorem 2.4.6.1 and Lemma 2.4.6.4, April 2017, pp. 136–137](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=154)
use the lifting test against monomorphic categorical equivalences. We use
`SSet.quasicategory_iff_categoricalFibrations_terminal_from` for this test
and the Book's HTT 2.2.5.8 comparison to express the test using
`SimplicialMap.IsCategoricalEquivalence`.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet

universe u

namespace HigherToposTheory

/-- A simplicial set is a quasicategory exactly when its terminal map lifts
against the monomorphisms that are Book categorical equivalences. -/
theorem quasicategory_iff_lifts_mono_categoricalEquivalence (C : SSet.{u}) :
    C.Quasicategory ↔
      ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], SimplicialMap.IsCategoricalEquivalence i →
        HasLiftingProperty i (terminal.from C) := by
  rw [SSet.quasicategory_iff_categoricalFibrations_terminal_from]
  constructor
  · intro h A B i hi he
    exact h i ⟨hi, he.categoricalEquivalences⟩
  · intro h A B i hi
    let : Mono i := hi.1
    exact h i (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i hi.2)

/-- HTT Lemma 2.4.6.4. A monomorphic categorical equivalence with
quasicategory source admits a retraction. -/
theorem SimplicialMap.IsCategoricalEquivalence.exists_retraction
    {C D : SSet.{u}} [C.Quasicategory] {i : C ⟶ D} [Mono i]
    (hi : SimplicialMap.IsCategoricalEquivalence i) : ∃ r : D ⟶ C, i ≫ r = 𝟙 C :=
  LeanFormalizations.Quasicategories.extends_of_mono_categoricalEquivalence
    i hi.categoricalEquivalences (𝟙 C)

end HigherToposTheory
