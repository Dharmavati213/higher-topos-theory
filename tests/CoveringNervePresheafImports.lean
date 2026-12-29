module

import HigherToposTheory.Chapter7.CoveringNervePresheaf

/-!
Import and public-exposure check for `HigherToposTheory.Chapter7.CoveringNervePresheaf`.
-/

open CategoryTheory Opposite SSet

namespace HigherToposTheory.Tests

def coveringNervePresheafExports : List Lean.Name :=
  [ ``HigherToposTheory.simplicialKanQuillenModel,
    ``HigherToposTheory.simplicialKanQuillenModel_cofibrations,
    ``HigherToposTheory.simplicialKanQuillenModel_fibrations,
    ``HigherToposTheory.simplicialKanQuillenModel_weakEquivalences,
    ``HigherToposTheory.simplicialKanQuillenModel_boundary_cofibration,
    ``HigherToposTheory.sieveSimplicialPresheaf,
    ``HigherToposTheory.representableSimplicialPresheaf,
    ``HigherToposTheory.coveringNervePresheaf,
    ``HigherToposTheory.coveringNervePresheaf_map_apply,
    ``HigherToposTheory.coveringNerveSubConstant,
    ``HigherToposTheory.coveringNerveSubConstant_app_apply,
    ``HigherToposTheory.mono_coveringNerveSubConstant,
    ``HigherToposTheory.coveringNervePresheaf_map,
    ``HigherToposTheory.coveringNervePresheaf_map_app_apply,
    ``HigherToposTheory.coveringNervePresheaf_isInitial_of_isEmpty,
    ``HigherToposTheory.coveringNervePresheaf_punit_iso,
    ``HigherToposTheory.projectiveCofibration_coveringNervePresheaf_map_of_boundaryCofib,
    ``HigherToposTheory.projectiveCofibration_coveringNervePresheaf_map,
    ``HigherToposTheory.projectiveCofibrant_coveringNervePresheaf,
    ``HigherToposTheory.coveringNerveToSieve,
    ``HigherToposTheory.coveringNerveToSieve_unique,
    ``HigherToposTheory.isWeaklyContractible_orderedSimplex,
    ``HigherToposTheory.diagramWeakEquivalence_coveringNerveToSieve,
    ``HigherToposTheory.presheafTensor,
    ``HigherToposTheory.presheafTensorMapRight,
    ``HigherToposTheory.coveringNerveEval,
    ``HigherToposTheory.coveringNerveEval_map,
    ``HigherToposTheory.coveringNerveEval_punit_iso ]

-- Verify modern-`module` `@[expose]` definitional unfolding for public definitions:

example {B : Type _} [Preorder B] {U : Type _} [LinearOrder U] (s : U → B) (V : Bᵒᵖ) :
    (HigherToposTheory.coveringNervePresheaf s).obj V =
      HigherToposTheory.orderedSimplex { u : U // V.unop ≤ s u } :=
  rfl

example {B : Type _} [Preorder B] (𝒮 : Set B) (h𝒮 : IsLowerSet 𝒮) (V : Bᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    ((HigherToposTheory.sieveSimplicialPresheaf 𝒮 h𝒮).obj V).obj n =
      ULift (PLift (V.unop ∈ 𝒮)) :=
  rfl

example {B : Type _} [Preorder B] (U₀ : B) :
    HigherToposTheory.representableSimplicialPresheaf U₀ =
      HigherToposTheory.sieveSimplicialPresheaf (Set.Iic U₀) (fun _ _ hle hU ↦ hle.trans hU) :=
  rfl

example {B : Type _} [Preorder B] {U : Type _} [LinearOrder U]
    (F : Bᵒᵖ ⥤ SSet) (s : U → B) (n : SimplexCategoryᵒᵖ) :
    (HigherToposTheory.coveringNerveEval F s).obj n =
      (HigherToposTheory.presheafTensor (HigherToposTheory.coveringNervePresheaf s)
        (stdSimplex.obj n.unop) ⟶ F) :=
  rfl

example {B : Type _} [Preorder B] (P : Bᵒᵖ ⥤ SSet) (K : SSet) (V : Bᵒᵖ) :
    (HigherToposTheory.presheafTensor P K).obj V =
      MonoidalCategory.tensorObj (P.obj V) K :=
  rfl

end HigherToposTheory.Tests
