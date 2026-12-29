module

import HigherToposTheory.Chapter5.SingularRealizationFilteredness
import HigherToposTheory.Chapter5.FilteredTopologicalCategoryComparison
import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.SingleObj
import LeanFormalizations.Quasicategories.FinalObjects

/-!
The multiplicative monoid of natural numbers gives a one-object category
with distinct arrows that can be equalized by zero. In the singular
enrichment, these arrows give distinct vertices at the two ends of an
actual simplicial zero-sphere. The realization transfer then exhibits
postcomposition making that sphere map freely nullhomotopic.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.TopologicalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.SingularRealizationFilteredness

noncomputable section

attribute [local instance] CategoryTheory.uliftCategory

private abbrev Objects := ULift.{1} (SingleObj ℕ)
private abbrev star : Objects := ULift.up (SingleObj.star ℕ)
private abbrev T : TopologicalCategory.{0, 1} := discreteTopologicalCategory Objects
private abbrev D := singularEnrichment T

private theorem ordinaryFiltered : CategoryTheory.IsFiltered Objects where
  cocone_objs _ _ := ⟨star, (1 : ℕ), (1 : ℕ), trivial⟩
  cocone_maps _ _ f g := ⟨star, (0 : ℕ), by change 0 * (f : ℕ) = 0 * (g : ℕ); simp⟩
  nonempty := ⟨star⟩

private abbrev HomSpace := ((show T from star) ⟶[CompactlyGeneratedWeakHausdorff.{0}] star)
private abbrev object : D := star
private abbrev Hom := (object ⟶[SSet.{0}] object)

private def arrowVertex (k : ℕ) : Hom _⦋0⦌ :=
  (singularVertexEquiv HomSpace).symm (show HomSpace.obj from k)

private def sphereMap : (∂Δ[1] : SSet.{0}) ⟶ Hom :=
  boundaryOneOfVertices (arrowVertex 1) (arrowVertex 2)

example : boundary.ι (0 : Fin 2) ≫ sphereMap ≠ boundary.ι (1 : Fin 2) ≫ sphereMap := by
  intro h
  have face (i : Fin 2) := boundaryOneOfVertices_face
    (yonedaEquiv.symm (arrowVertex 1)) (yonedaEquiv.symm (arrowVertex 2)) i
  simp only [Equiv.apply_symm_apply] at face
  unfold sphereMap at h
  rw [face 0, face 1] at h
  have h' := congrArg (fun f ↦ singularVertexEquiv HomSpace (SSet.yonedaEquiv f)) h
  simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 from by decide,
    Equiv.apply_symm_apply, arrowVertex] at h'
  have h₂ := Equiv.apply_symm_apply (singularVertexEquiv HomSpace) (show HomSpace.obj from (2 : ℕ))
  have h₁ := Equiv.apply_symm_apply (singularVertexEquiv HomSpace) (show HomSpace.obj from (1 : ℕ))
  exact (by decide : (2 : ℕ) ≠ 1) (h₂.symm.trans (h'.trans h₁))

example : ∃ (z : D) (g : (object ⟶[SSet.{0}] z) _⦋0⦌)
    (b : (object ⟶[SSet.{0}] z) _⦋0⦌),
    Nonempty (SSet.Homotopy (sphereMap ≫ FilteredSimplicialCategory.postcompose object g)
      (SSet.const b)) := by
  have hT := (isFiltered_discreteTopologicalCategory_iff Objects).2 ordinaryFiltered
  have hS := (isFiltered_singularEnrichment_iff T).2 hT
  let compare := isFiltered_cgRealizationEnrichment_iff D (singularEnrichmentHom_kanComplex T)
  have hR := compare.2 hS
  exact (compare.1 hR).2 star star 0 sphereMap

end

end HigherToposTheory.Examples.SingularRealizationFilteredness
