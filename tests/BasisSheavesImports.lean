module

import HigherToposTheory.Chapter7.BasisSheaves

/-!
Import and exposure check for `HigherToposTheory.Chapter7.BasisSheaves`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``IsBasisSheaf,
  ``basisInclusion,
  ``isSheaf_of_isPointwiseRightKanExtension,
  ``exists_isSheaf_basisInclusion_comp_eq,
  ``exists_mem_sheavesOfSpace_basisInclusion_comp_eq]

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}}

-- Descent on a basis unfolds to the cone condition for the sieves of the basis.
example (B : Set (Opens X)) (G : nerve Bᵒᵖ ⟶ C) :
    IsBasisSheaf B G ↔ ∀ (U : B) (S : Set B), IsLowerSet S → (∀ V ∈ S, V ≤ U) →
      (U.1 : Set X) ⊆ ⋃ V ∈ S, (V.1 : Set X) → IsLimitDiagram (posetCone (· ∈ S) U ≫ G) :=
  Iff.rfl

-- The inclusion of the basis sends a member of the basis to itself.
example (B : Set (Opens X)) (V : B) :
    (basisInclusion B).app (op ⦋0⦌) (posetOpVertex V) = posetOpVertex V.1 :=
  ComposableArrows.ext₀ rfl

