module

import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.CartesianJoyalHomotopyPullbacks

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev K : SSet.{0} := Λ[2, 1]
private abbrev e : I ⟶ K := horn₂₁.ι₀₁

-- Use the product square with the walking-arrow fiber and the first edge of the inner horn.
-- The gap has both the original whiskered edge and the original product projection.
example : ¬ K.Quasicategory ∧
    ∃ (X' B' Y' : SSet.{0}) (_ : Y'.Quasicategory) (p' : X' ⟶ Y') (q' : B' ⟶ Y')
      (k : K ⟶ Y') (i : I ⊗ K ⟶ X') (j : I ⟶ B') (g : I ⊗ I ⟶ pullback p' q'),
      categoricalFibrations p' ∧ categoricalFibrations q' ∧ categoricalEquivalences k ∧
        categoricalEquivalences i ∧ categoricalEquivalences j ∧ categoricalEquivalences g ∧
        g ≫ pullback.fst p' q' = (I ◁ e) ≫ i ∧
        g ≫ pullback.snd p' q' = snd I I ≫ j := by
  have sq : IsPullback (I ◁ e) (snd I I) (snd I K) e := by
    apply IsPullback.mk' (by simp)
    · intro U f g ha hb
      apply CartesianMonoidalCategory.hom_ext
      · simpa using congrArg (· ≫ fst I K) ha
      · exact hb
    · intro U f g h
      refine ⟨lift (f ≫ fst I K) g, ?_, by simp⟩
      apply CartesianMonoidalCategory.hom_ext <;> simp [h]
  let : I.Quasicategory := quasicategory_stdSimplex 1
  have hf : IsBifibration (𝟙 (I ⊗ K)) :=
    ⟨⟨MorphismProperty.of_isIso _ _⟩, fun _ _ _ _ _ ↦ inferInstance,
      fun _ _ _ _ _ ↦ inferInstance⟩
  have hp : IsCartesianFibration (snd I K) := by
    simpa only [Category.id_comp] using hf.isCartesianFibration_snd
  obtain ⟨X', B', Y', hY', p', q', k, i, j, hi, hj, hp', hq', hk, ei, ej, eg⟩ :=
    (IsJoyalHomotopyCartesianOver.of_isPullback sq hp).exists_replacement
  exact ⟨not_quasicategory_horn_two_one, X', B', Y', hY', p', q', k, i, j, _, hp', hq',
    hk, ei, ej, eg, joyalPullbackGapOver_fst _ _ _ _ _ _, joyalPullbackGapOver_snd _ _ _ _ _ _⟩
