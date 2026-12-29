module

public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Fibrancy in the Joyal model structure

[HTT Theorem 2.4.6.1 and Lemma 2.4.6.4, April 2017, pp. 136–137](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=154)
use the lifting test against monomorphic categorical equivalences.
The criterion in [Corollary 2.4.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=155)
then describes fibrations over a quasicategory by exact equivalence-edge lifts. We use
`SSet.quasicategory_iff_categoricalFibrations_terminal_from` for this test
and the Book's HTT 2.2.5.8 comparison to express the test using
`SimplicialMap.IsCategoricalEquivalence`.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet SSet.HomotopyCategory
open scoped Simplicial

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

/-- HTT Corollary 2.4.6.5. Over a quasicategory, lifting against monomorphic Book
categorical equivalences is equivalent to inner fibrancy and lifting equivalence
edges with their exact prescribed source and image. -/
theorem lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges
    {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) :
    (∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], SimplicialMap.IsCategoricalEquivalence i →
      HasLiftingProperty i p) ↔
    InnerFibration p ∧
      ∀ (a : (Δ[0] : SSet.{u}) ⟶ C) (e : (Δ[1] : SSet.{u}) ⟶ D),
        a ≫ p = stdSimplex.δ (1 : Fin 2) ≫ e →
        IsIso (homMk (Edge.mk' (SSet.yonedaEquiv e))) →
        ∃ l : (Δ[1] : SSet.{u}) ⟶ C,
          stdSimplex.δ (1 : Fin 2) ≫ l = a ∧ l ≫ p = e ∧
            IsIso (homMk (Edge.mk' (SSet.yonedaEquiv l))) := by
  have hTest :
      (∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], SimplicialMap.IsCategoricalEquivalence i →
        HasLiftingProperty i p) ↔ categoricalFibrations p := by
    constructor
    · intro h A B i hi
      let : Mono i := hi.1
      exact h i (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i hi.2)
    · intro h A B i hi hEq
      exact h i ⟨hi, hEq.categoricalEquivalences⟩
  rw [hTest, categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  constructor
  · rintro ⟨hp, hLift⟩
    let : InnerFibration p := hp
    let : C.Quasicategory := quasicategory_of_innerFibration p
    refine ⟨hp, fun a e ha he ↦ ?_⟩
    obtain ⟨l, hs, hl, hInv⟩ := hLift a e ha ((isIso_homMk_iff_nonempty_invStruct _).1 he)
    exact ⟨l, hs, hl, (isIso_homMk_iff_nonempty_invStruct _).2 hInv⟩
  · rintro ⟨hp, hLift⟩
    let : InnerFibration p := hp
    let : C.Quasicategory := quasicategory_of_innerFibration p
    refine ⟨hp, fun a e ha he ↦ ?_⟩
    obtain ⟨l, hs, hl, hIso⟩ := hLift a e ha ((isIso_homMk_iff_nonempty_invStruct _).2 he)
    exact ⟨l, hs, hl, (isIso_homMk_iff_nonempty_invStruct _).1 hIso⟩

end HigherToposTheory
