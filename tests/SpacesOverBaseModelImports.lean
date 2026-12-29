module

import HigherToposTheory.Chapter7.SpacesOverBaseModel

/-! Narrow-import API test for HTT 7.1.2.1–7.1.2.3 (`SpacesOverBaseModel`). -/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``spacesOverBaseWeakEquivalences,
  ``spacesOverBaseFibrations,
  ``spacesOverBaseCofibrations,
  ``spacesOverBaseGeneratingCofibrations,
  ``spacesOverBaseGeneratingTrivialCofibrations,
  ``spacesOverBaseWeakEquivalences_iff_hasSimplicialHomotopyInverse,
  ``spacesOverBaseGeneratingCofibrations_rlp,
  ``spacesOverBaseGeneratingTrivialCofibrations_rlp,
  ``spacesOverBaseModelCategory,
  ``spacesOverBaseModelCategory_weakEquivalences,
  ``spacesOverBaseModelCategory_fibrations,
  ``spacesOverBaseModelCategory_cofibrations,
  ``spacesOverBaseModelCategory_trivialFibrations,
  ``spacesOverBaseModelCategory_trivialCofibrations,
  ``spacesOverBaseModelCategory_unique,
  ``ThreePt,
  ``threePtSpace,
  ``threePtBasis₁,
  ``threePtBasis₂,
  ``isTopologicalBasis_threePtBasis₁,
  ``isTopologicalBasis_threePtBasis₂,
  ``spacesOverBaseModelCategory_depends_on_basis,
  ``simplicialPresheafEnrichedOrdinaryCategory,
  ``simplicialPresheafSimplicialTensorCotensor,
  ``projectiveKanQuillen_isModelCompatible,
  ``projectiveKanQuillen_isSimplicialModelCategory,
  ``spacesOverBaseEnrichedOrdinaryCategory,
  ``overTensorSimplexIso,
  ``spacesOverBaseSimplicialTensorCotensor,
  ``spacesOverBase_isModelCompatible,
  ``spacesOverBase_isSimplicialModelCategory,
  ``relativeRealizationFunctor,
  ``relativeSingularOnBasisEnrichedFunctor,
  ``relativeRealizationAdjunction,
  ``relativeRealization_enrichedAdjunctionHom_eq,
  ``relativeRealization_isIso_enrichedAdjunctionHom,
  ``relativeRealization_isQuillenAdjunction,
  ``relativeRealization_preservesColimits,
  ``relativeRealization_representableIso,
  ``relativeRealization_tensorIso]

example (X : TopCat.{u}) (B : Set (Opens X)) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    IsSimplicialModelCategory.{u} (Over X) ∧
      IsSimplicialModelCategory.{u} (Bᵒᵖ ⥤ SSet.{u}) ∧
      IsQuillenAdjunction (relativeRealizationAdjunction X B) ∧
      (∀ (F : Bᵒᵖ ⥤ SSet.{u}) (p : Over X),
        IsIso (enrichedAdjunctionHom (relativeRealizationAdjunction X B) F p)) :=
  ⟨spacesOverBase_isSimplicialModelCategory X B,
   projectiveKanQuillen_isSimplicialModelCategory B,
   relativeRealization_isQuillenAdjunction X B,
   relativeRealization_isIso_enrichedAdjunctionHom X B⟩
