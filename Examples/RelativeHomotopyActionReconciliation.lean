module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.RelativeHomotopyPointedBoundary
import HigherToposTheory.Chapter6.RelativeHomotopyActionReconciliation
import all Examples.RelativeHomotopyDeltaComparison
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.SpacesVsSetSheaves
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# The pullback group for Bool → B(ℤ/2) → *

Reuse the moving triangle and its non-equivalence proofs from the incident
boundary example. The same slice pullback gives a Cartesian comparison
and a multiplicative reflection of the sphere evaluation.
-/

open HigherToposTheory.Examples.RelativeHomotopyDeltaComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open HigherToposTheory.RelativeHomotopyActionReconciliation
open HigherToposTheory.SpacesVsSetSheaves
open scoped Simplicial MonObj

universe u

namespace HigherToposTheory.Examples.RelativeHomotopyActionReconciliation

noncomputable section


example :
    let σ := HigherToposTheory.Examples.RelativeHomotopyDeltaComparison.spacesCompStruct boolToBZ2.{u} collapseBZ2.{u}
    letI : (RelativeHomotopyBoundary.pointSlice spaces.{u}
        (spaces.ofKan boolSpace.{u})).Quasicategory := quasicategory_simplicialOvercategory _
    letI : HasFiniteProducts (RelativeHomotopyBoundary.pointSlice spaces.{u}
        (spaces.ofKan boolSpace.{u})).HomotopyCategory :=
      (isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{u}
        (spaces.ofKan boolSpace.{u})).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice spaces.{u}
        (spaces.ofKan boolSpace.{u})).HomotopyCategory :=
      CartesianMonoidalCategory.ofChosenFiniteProducts
        (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
    ¬ IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{u}) ∧
    ¬ IsIso (homMk (spacesEdgeOfHom boolToBZ2.{u})) ∧
    ∃ (τ : SphereTruncation (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})) 1)
      (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
      (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0)
      (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge) 0))
      (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge)).IsAssociatedRight F)
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback (spacesEdgeOfHom boolToBZ2.{u}) F))
      (H : _),
      IsCartesianSourceComparison σ τ P F H B ∧
      (letI := originalSourceEvalGrpObj isInfinityTopos_spaces.{u}
          (f := spacesEdgeOfHom boolToBZ2.{u}) τ F hF
       letI := originalSourceGrpObj isInfinityTopos_spaces.{u} hF B
       IsMonHom (homMk (originalSphereUnit τ (typedSlicePullback (spacesEdgeOfHom boolToBZ2.{u}) F)))) := by
  intro σ
  let : (RelativeHomotopyBoundary.pointSlice spaces.{u}
      (spaces.ofKan boolSpace.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let hEx := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{u}
    (spaces.ofKan boolSpace.{u})
  let : HasFiniteProducts (RelativeHomotopyBoundary.pointSlice spaces.{u}
      (spaces.ofKan boolSpace.{u})).HomotopyCategory := hEx.hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice spaces.{u}
      (spaces.ofKan boolSpace.{u})).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  obtain ⟨ht, hf, _, _, _, τ, P, υ, F, ⟨H, hH⟩, _⟩ :=
    exists_nontrivial_deltaBoundaryComparison_spaces.{u} 0
  obtain ⟨B, hB⟩ := exists_originalTriangleBoundary_isCartesianSourceComparison
    isInfinityTopos_spaces.{u} σ 0 τ P υ F H hH
  exact ⟨ht, hf, τ, P, υ, F, ⟨H, hH⟩, B, H, hB,
    originalSphereUnit_isMonHom isInfinityTopos_spaces.{u} ⟨H, hH⟩ B⟩

end

end HigherToposTheory.Examples.RelativeHomotopyActionReconciliation
