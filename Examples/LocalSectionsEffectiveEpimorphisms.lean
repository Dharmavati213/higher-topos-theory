module

import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Skyscraper sheaves covering the final sheaf

Let `x` be a point of `X` and `A` a type. The skyscraper sheaf at `x` with values `A` has a section
on `V` exactly when `x ∉ V` or `A` is nonempty. By the local criterion, its map to a final sheaf is
an effective epimorphism exactly when `A` is nonempty. For `A` empty on a `T₁` space, every point
other than `x` has a neighborhood with a section, so the criterion fails at the single point `x`.
-/

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LocalSectionsEffectiveEpimorphisms

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The skyscraper sheaf at `x` with values `A` has a section on `V` exactly when `x ∈ V` implies
that `A` is nonempty. -/
theorem nonempty_sheafSections_skyscraperSheaf_iff (x : X) (A : Type u) (V : Opens X) :
    Nonempty ((sheafSections (skyscraperSheaf x A) V) _⦋0⦌) ↔ (x ∈ V → Nonempty A) := by
  constructor
  · rintro ⟨s⟩ hx
    exact ⟨skyscraperSectionsEquiv x A V (π₀.mk s) ⟨hx⟩⟩
  · intro h
    obtain ⟨c⟩ : Nonempty (PLift (x ∈ V) → A) := by
      by_cases hx : x ∈ V
      · obtain ⟨a⟩ := h hx
        exact ⟨fun _ ↦ a⟩
      · exact ⟨fun h ↦ (hx h.down).elim⟩
    obtain ⟨s, -⟩ := π₀.mk_surjective ((skyscraperSectionsEquiv x A V).symm c)
    exact ⟨s⟩

/-- **A skyscraper sheaf covers the final sheaf exactly when its values are nonempty.** Both
directions of the local criterion are used: a neighborhood of `x` with a section forces `A` to be
nonempty, and conversely. -/
theorem isEffectiveEpimorphism_skyscraperSheaf_iff (x : X) (A : Type u)
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : SSet.Edge (skyscraperSheaf x A) t) : IsEffectiveEpimorphism f ↔ Nonempty A := by
  rw [isEffectiveEpimorphism_iff_forall_exists_nonempty_sheafSections ht]
  simp only [nonempty_sheafSections_skyscraperSheaf_iff]
  refine ⟨fun h ↦ ?_, fun h _ ↦ ⟨⊤, trivial, fun _ ↦ h⟩⟩
  obtain ⟨V, hxV, hV⟩ := h x
  exact hV hxV

/-- **Failure at a single point.** On a `T₁` space the empty skyscraper sheaf at `x` has a section
on a neighborhood of every point other than `x`, but its map to a final sheaf is not an effective
epimorphism. -/
theorem skyscraperSheaf_empty_not_isEffectiveEpimorphism [T1Space X] (x : X) :
    (∀ y ≠ x, ∃ V : Opens X, y ∈ V ∧
      Nonempty ((sheafSections (skyscraperSheaf x PEmpty.{u + 1}) V) _⦋0⦌)) ∧
    ∀ f : SSet.Edge (skyscraperSheaf x PEmpty.{u + 1}) (openSubterminal (⊤ : Opens X)),
      ¬ IsEffectiveEpimorphism f := by
  refine ⟨fun y hy ↦ ⟨⟨{x}ᶜ, isOpen_compl_singleton⟩, hy, ?_⟩, fun f hf ↦ ?_⟩
  · exact (nonempty_sheafSections_skyscraperSheaf_iff x _ _).2 fun hx ↦ (hx rfl).elim
  · obtain ⟨a⟩ :=
      (isEffectiveEpimorphism_skyscraperSheaf_iff x _ isFinal_openSubterminal_top f).1 hf
    exact a.elim

/-- A map to the final sheaf exists, so the statements above are not vacuous. -/
example (x : X) (A : Type u) [Nonempty A] :
    ∃ f : SSet.Edge (skyscraperSheaf x A) (openSubterminal (⊤ : Opens X)),
      IsEffectiveEpimorphism f := by
  obtain ⟨e, h₁, h₀⟩ := (isFinal_openSubterminal_top (X := X)).exists_hom (skyscraperSheaf x A)
  exact ⟨SSet.Edge.mk e h₁ h₀, (isEffectiveEpimorphism_skyscraperSheaf_iff x A
    isFinal_openSubterminal_top _).2 inferInstance⟩

end HigherToposTheory.Examples.LocalSectionsEffectiveEpimorphisms
