module

import HigherToposTheory

open CategoryTheory HigherToposTheory

universe u v

variable {J : Type u} [Category.{v} J]

example (R : ReedyCategory J) (X : J) : ¬ reedyStep R.left R.right X X :=
  fun h ↦ (reedyStep_iff.mp h).1 rfl

example (R : ReedyCategory J) {X Y : J} (f : X ⟶ Y)
    (hl : R.left f) (hr : R.right f) : IsIso f := by
  have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
  have lift := (R.factorizationSystem.left_iff f).mp hl f hr
  obtain ⟨g, ⟨hg, hg'⟩, _⟩ := hasUniqueLiftingProperty_iff.mp lift sq
  exact ⟨⟨g, hg, hg'⟩⟩
