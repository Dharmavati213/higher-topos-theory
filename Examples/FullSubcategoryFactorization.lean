module

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace FullSubcategoryFactorizationExamples

private abbrev source := coherentIso.sourceInclusion.{0}

-- The full image uses the vertex actually hit by the source inclusion.
-- The other vertex is isomorphic to it in the target.
example : SimplicialMap.IsCategoricalEquivalence (toFullVertexImagePullback source) ∧
    coherentIso.x₁ ∉ (fullVertexImage source).obj (op ⦋0⦌) := by
  have hSource : SimplicialMap.IsFullyFaithful source :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
      ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1
        coherentIso.categoricalEquivalence_sourceInclusion).2
  refine ⟨hSource.isCategoricalEquivalence_toFullVertexImagePullback, ?_⟩
  intro h
  obtain ⟨v, hv⟩ : coherentIso.x₁ ∈ Set.range (source.app (op ⦋0⦌)) :=
    (mem_fullSubcategory_obj_zero _ _).1 h
  have h0 : source.app (op ⦋0⦌) v = coherentIso.x₀ := by
    have he : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ source) = source.app (op ⦋0⦌) v := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← he]
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm v) (𝟙 _), Category.id_comp]
    change SSet.yonedaEquiv coherentIso.sourceInclusion.{0} = coherentIso.x₀
    rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const]
  exact Bool.false_ne_true
    (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) (h0.symm.trans hv))

end FullSubcategoryFactorizationExamples
