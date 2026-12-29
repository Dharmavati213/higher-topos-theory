module

import HigherToposTheory

open CategoryTheory Limits HigherToposTheory

/-- The public comparison can match subcolimits containing designated indices
on both sides. -/
example {A B : Type 0} [PartialOrder A] [PartialOrder B] {C : Type*} [Category C]
    [HasColimitsOfSize.{0, 0} C] {κ τ : Cardinal.{0}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hκτ : κ < τ) [IsCardinalFiltered A τ] [IsCardinalFiltered B τ] (F : A ⥤ C) (G : B ⥤ C)
    [∀ a, IsCardinalPresentable (F.obj a) τ] [∀ b, IsCardinalPresentable (G.obj b) τ]
    (e : colimit F ≅ colimit G) (a : A) (b : B) :
    ∃ S : Set A, ∃ T : Set B, a ∈ S ∧ b ∈ T ∧
      Nonempty (colimit (S.mono_coe.functor ⋙ F) ≅ colimit (T.mono_coe.functor ⋙ G)) := by
  have hτ : Cardinal.aleph0 ≤ τ := Cardinal.IsRegular.aleph0_le Fact.out
  have ha : HasCardinalLT ({a} : Set A) τ := hasCardinalLT_of_finite _ _ hτ
  have hb : HasCardinalLT ({b} : Set B) τ := hasCardinalLT_of_finite _ _ hτ
  obtain ⟨S, T, hS, hT, _, _, _, _, e', _⟩ :=
    exists_matching_filtered_subcolimits hκτ F G e ha hb
  exact ⟨S, T, hS (by simp), hT (by simp), ⟨e'⟩⟩
