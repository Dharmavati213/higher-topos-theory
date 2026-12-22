module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import all HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# Arrows inverted by a class of objects
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}}

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "ho" => SSet.HomotopyCategory.homMk

open LocalEquivalences in
/-- foo -/
theorem isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition z f) ↔ IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of H (vtx C z))) := by
  have h₁ := isIso_map_edgePrecomp_iff_representableSectionRestriction f z
  rw [map_edgePrecomp_eq_eHomWhiskerRight] at h₁
  have h₂ := isIso_reverseEdgeTransport_iff_geometricRestriction
    (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)) (rightFibrations_leftJoinExtensionsProjection _) f
  have hw : (simplicialOvercategoryIsoShared (SSet.const (X := Δ[0]) z)).hom ≫
      leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z) =
        simplicialOvercategoryProjection (SSet.const z) :=
    simplicialOvercategoryIsoShared_projection _
  have hr : rightFibrations (simplicialOvercategoryProjection
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _)
  have h₃ := geometric_restrict_iff_of_right hr f (stdSimplex.δ (1 : Fin 2))
  have h₄ := geometric_sectionSpaceRestriction_iff_of_targetIso
    (simplicialOvercategoryIsoShared _) hw f (stdSimplex.δ (1 : Fin 2))
  have h₅ := h₂.trans (h₄.symm.trans h₃.symm)
  exact h₅.trans h₁.symm

/-- An edge all of whose precomposition maps into the objects of `P` are invertible. -/
def IsInvertedBy (P : ObjectProperty C.HomotopyCategory) {a b : C _⦋0⦌} (e : Edge a b) : Prop :=
  ∀ z : C _⦋0⦌, P (SSet.HomotopyCategory.mk z) →
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e) (vtx C z))

open LocalEquivalences in
theorem isInvertedBy_iff [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    {a b : C _⦋0⦌} (e : Edge a b) :
    IsInvertedBy P e ↔ ∀ z : C _⦋0⦌, P (SSet.HomotopyCategory.mk z) →
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : C _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsInvertedBy P e' ↔ ∀ z : C _⦋0⦌, P (SSet.HomotopyCategory.mk z) →
        IsEquivalenceEdge (representedEdge z f) := by
    subst a' b'
    refine forall₂_congr fun z _ ↦ ?_
    rw [← Edge.ext he', homotopyEnrichmentEdge_raw,
      ← isIso_nativePrecomposition_iff_representedEdge,
      isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight]
    rfl
  exact step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)

end

end HigherToposTheory
