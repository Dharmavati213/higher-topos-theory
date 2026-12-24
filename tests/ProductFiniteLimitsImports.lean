module

import HigherToposTheory.Chapter7.ProductFiniteLimits

/-! Narrow-import surface check for `HigherToposTheory.Chapter7.ProductFiniteLimits`
(HTT Lemma 7.3.3.4). -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheoryTests.ProductFiniteLimitsImports

example : List Lean.Name :=
  [ ``HigherToposTheory.twoDiscrete,
    ``HigherToposTheory.twoDiscreteToHorn22,
    ``HigherToposTheory.productSpanOfSquare,
    ``HigherToposTheory.productSpanOfSquare_comp,
    ``HigherToposTheory.twoDiscreteJoinZeroIsoHorn22,
    ``HigherToposTheory.trivialKanFibrations_overcategoryRestrict_joinFinal,
    ``HigherToposTheory.isLimitDiagram_join_final_iff,
    ``HigherToposTheory.isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal,
    ``HigherToposTheory.simplicialOvercategoryProdIso,
    ``HigherToposTheory.isFinal_prod_iff,
    ``HigherToposTheory.isLimitDiagram_prod_iff,
    ``HigherToposTheory.isLimitDiagram_of_all_isFinal,
    ``HigherToposTheory.finalObjectsSubcategory,
    ``HigherToposTheory.isLimitDiagram_comp_finalObjectsSubcategory_ι,
    ``HigherToposTheory.isLimitDiagram_finalLeft_comp_iff,
    ``HigherToposTheory.isLimitDiagram_finalRight_comp_iff,
    ``HigherToposTheory.isLimitDiagram_finalLeft_iff,
    ``HigherToposTheory.isLimitDiagram_finalRight_iff,
    ``HigherToposTheory.productFinalBoundary,
    ``HigherToposTheory.isPushout_productFinalBoundary,
    ``HigherToposTheory.PreservesFiniteLimitDiagrams,
    ``HigherToposTheory.isPullbackSquare_tensorHom_of_isFinal,
    ``HigherToposTheory.isFinal_map_of_preservesFiniteLimitDiagrams,
    ``HigherToposTheory.productFiniteLimits_one_to_two,
    ``HigherToposTheory.productFiniteLimits_two_to_one,
    ``HigherToposTheory.IsPointwiseRightKanFromBoundary,
    ``HigherToposTheory.isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryCoLink,
    ``HigherToposTheory.productFiniteLimits_two_iff_three,
    ``HigherToposTheory.productFiniteLimits_tfae,
    ``HigherToposTheory.exists_isFinal_of_admitsFiniteColimits_op,
    ``HigherToposTheory.admitsFiniteColimits_op_prod,
    ``HigherToposTheory.productFiniteLimits_isLeftExact_tfae ]

example {E : SSet.{0}} (σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ E) :
    productSpanOfSquare σ =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ twoDiscreteToHorn22) ≫
        horn22LeftConeIsoSquare.hom ≫ σ := rfl

example {X Y : SSet.{0}} (F : X ⟶ Y) :
    PreservesFiniteLimitDiagrams F =
      (∀ (K : SSet.{0}) [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ X),
        IsLimitDiagram q → IsLimitDiagram (q ≫ F)) := rfl

example {C D E : SSet.{0}} (F : C ⊗ D ⟶ E) :
    IsPointwiseRightKanFromBoundary F =
      (∀ x : (C ⊗ D) _⦋0⦌,
        IsLimitDiagram
          (PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
            (SSet.yonedaEquiv.symm x) ≫ F)) := rfl

end HigherToposTheoryTests.ProductFiniteLimitsImports
