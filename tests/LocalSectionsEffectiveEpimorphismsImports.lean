module

import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
Import and exposure check for `HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms`.
-/

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``isEffectiveEpimorphism_of_forall_exists_nonempty_sheafSections,
  ``isEffectiveEpimorphism_iff_forall_exists_nonempty_sheafSections,
  ``isNConnective_zero_iff_forall_exists_nonempty_sheafSections,
  ``IsSheaf.isPointwiseRightKanExtension,
  ``sheavesOfSpace_le_pointwiseRightExtensions,
  ``isColimitDiagram_of_fullSubcategory,
  ``isColimitDiagram_of_fullSubcategory_le,
  ``isLimitDiagram_posetCone_congr,
  ``pre_app_comp_evalAtVertex,
  ``exists_isCechNerveOf_of_hasZeroTruncationLimits,
  ``hasZeroTruncationLimits_sheavesOfSpace,
  ``IsCechNerveOf.isSimplicialResolution_comp_sheafEvaluation]

variable {X : Type (u + 1)} [TopologicalSpace X]

-- The final sheaf `s_X` covers itself, seen from the narrow import: its sections on `X` are
-- nonempty because `X ≤ X`.
example : IsEffectiveEpimorphism (SSet.Edge.id (openSubterminal (⊤ : Opens X))) :=
  isEffectiveEpimorphism_of_forall_exists_nonempty_sheafSections isFinal_openSubterminal_top _
    fun _ ↦ ⟨⊤, trivial, nonempty_sheafSections_openSubterminal_iff.2 le_rfl⟩

-- Every morphism of `Shv(X)` has a Čech nerve.
example {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge F G) :
    ∃ V, IsCechNerveOf V f :=
  exists_isCechNerveOf_of_hasZeroTruncationLimits hasZeroTruncationLimits_sheavesOfSpace f
