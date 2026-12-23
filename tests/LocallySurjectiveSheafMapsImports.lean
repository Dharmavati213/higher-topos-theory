module

import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.CanonicalTopologyEffectiveEpimorphisms
import HigherToposTheory.Chapter6.LocalizedOuterCones

/-!
Import regression test: HTT Lemma 6.2.4.5 and Proposition 6.2.4.6 and the statements used in their
proofs are available from the narrow imports. The lemma is applied to a map which is surjective on
all homotopy classes of maps from representable presheaves, for every topology.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory HigherToposTheory.SiteSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.LocalEquivalences.isLocal_of_isLimitDiagram
  , ``HigherToposTheory.isColimitDiagram_of_isLocalizationMorphism_apexEdge
  , ``HigherToposTheory.SiteSheaves.admitsFiniteColimits_op_sheavesOnSite
  , ``HigherToposTheory.SiteSheaves.isLeftExact_sheavesOnSite_ι
  , ``HigherToposTheory.SiteSheaves.liftingSieve
  , ``HigherToposTheory.SiteSheaves.liftingSieve_homMk_iff
  , ``HigherToposTheory.SiteSheaves.IsLocallySurjective
  , ``HigherToposTheory.SiteSheaves.isLocallySurjective_iff_liftingSieve_mem
  , ``HigherToposTheory.SiteSheaves.exists_comp_eq_iff_mem_range
  , ``HigherToposTheory.SiteSheaves.IsLocallySurjective.isLocalEquivalence_of_isMonomorphism
  , ``HigherToposTheory.SiteSheaves.isEffectiveEpimorphism_of_isLocallySurjective
  , ``HigherToposTheory.InfinityMonoOver.isStableUnderSmallColimits_factors
  , ``HigherToposTheory.IsEffectiveEpimorphism.isIso_of_forall_factors
  , ``HigherToposTheory.SiteSheaves.isLocallySurjective_map_rightAdjoint
  , ``HigherToposTheory.SiteSheaves.isEffectiveEpimorphism_map_rightAdjoint_factorization
  , ``HigherToposTheory.IsInfinityTopos.exists_rightAdjoint_factorization_isEffectiveEpimorphism
  ]

universe u

example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {F' F : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌} (p : (sheavesOnSite J : SSet.{u + 1}).Edge F' F)
    (hp : ∀ (c : C _⦋0⦌) (η : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c) ⟶
      HomotopyCategory.mk F.val), ∃ k, k ≫ homMk (p.map (sheavesOnSite J).ι) = η) :
    IsEffectiveEpimorphism p :=
  isEffectiveEpimorphism_of_isLocallySurjective p fun c η ↦ ⟨⊤, by
    rw [OrderIso.map_top]
    exact J.top_mem' c, fun _ g _ ↦ hp _ (homMk (yonedaEdge g) ≫ homMk η)⟩
