module

public import HigherToposTheory.Chapter6.CechDegeneracyConnectivity
public import HigherToposTheory.Chapter6.ConstantConeTruncation
import all HigherToposTheory.Chapter6.ConnectiveMorphisms
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.Idempotents

/-!
# Connective morphisms and truncated objects

stub
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal boundaryLastVertex)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open AugmentedSimplicialObjectIn

/-- A right fibration `ρ : E ⟶ C` such that `E` has colimits of simplicial objects and `ρ` reflects
them. The induction below runs over all such `ρ` at the same time. -/
private structure HasReflectedRealizations {E C : SSet.{u}} (ρ : E ⟶ C) : Prop where
  isRightFibration : IsRightFibration ρ
  exists_isInfinityColimit (p : (simplexCategoryNerve.{u}).op ⟶ E) : ∃ c, IsInfinityColimit p c
  isColimitDiagram (q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ E) :
    IsColimitDiagram (q ≫ ρ) → IsColimitDiagram q

private theorem hasReflectedRealizations_id {C : SSet.{u}}
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c) :
    HasReflectedRealizations (𝟙 C) where
  isRightFibration := (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.id_mem _ _)
  exists_isInfinityColimit := hC
  isColimitDiagram q hq := by rwa [Category.comp_id] at hq

private theorem HasReflectedRealizations.slice {E C K : SSet.{u}} [E.Quasicategory] {ρ : E ⟶ C}
    (h : HasReflectedRealizations ρ) (d : K ⟶ E) :
    HasReflectedRealizations (simplicialOvercategoryProjection d ≫ ρ) where
  isRightFibration := (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.comp_mem _ _ _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection d))
    ((isRightFibration_iff_rightFibrations _).1 h.isRightFibration))
  exists_isInfinityColimit p := by
    obtain ⟨c, hc, -⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp d p
      (h.exists_isInfinityColimit _)
    exact ⟨c, hc⟩
  isColimitDiagram q hq :=
    (isColimitDiagram_iff_isColimitDiagram_comp_projection d q (h.exists_isInfinityColimit _)).2
      (h.isColimitDiagram _ (by rwa [Category.assoc]))

/-- Morphisms which are `(k - 1)`-connective over `C` have the extension property for
`(k - 2)`-truncated objects. -/
private def ExtensionProperty (C : SSet.{u}) (k : ℕ) : Prop :=
  ∀ ⦃E : SSet.{u}⦄ [E.Quasicategory] ⦃ρ : E ⟶ C⦄, HasReflectedRealizations ρ →
    ∀ ⦃α β : E _⦋0⦌⦄ (g : Edge α β), IsNConnective (ConnectivityAmbient.shiftedDegree k) (g.map ρ) →
      ∀ ⦃w : E _⦋0⦌⦄, IsTruncatedObject ((k : ℤ) - 2) w →
        ∀ u : HomotopyCategory.mk α ⟶ HomotopyCategory.mk w, ∃ v, homMk g ≫ v = u

variable {C : SSet.{u}}

private theorem extensionProperty_zero : ExtensionProperty C 0 := by
  intro E _ ρ _ α β g _ w hw u
  have hfin : IsFinal E w := (isTruncatedObject_neg_two_iff_isFinal w).1 (by simpa using hw)
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal w).2 hfin).isTerminal_homotopyCategory
  exact ⟨t.from _, t.hom_ext _ _⟩

/-- The extension property in the slices over constant spheres gives the whole mapping space. -/
private theorem isIso_nativePrecomposition_of_extensionProperty [C.Quasicategory] {k : ℕ}
    (hS : ∀ j ≤ k, ExtensionProperty C j) {E : SSet.{u}} [E.Quasicategory] {ρ : E ⟶ C}
    (h : HasReflectedRealizations ρ) {α β : E _⦋0⦌} (g : Edge α β)
    (hg : IsNConnective (ConnectivityAmbient.shiftedDegree k) (g.map ρ)) {w : E _⦋0⦌}
    (hw : IsTruncatedObject ((k : ℤ) - 2) w) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm g.edge)) := by
  refine isIso_nativePrecomposition_of_boundary g (hS k le_rfl h g hg hw)
    fun n A B e he u ↦ ?_
  let : (simplicialOvercategory (SSet.const w : (∂Δ[n + 1] : SSet.{u}) ⟶ E)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have heg : (e.map (simplicialOvercategoryProjection _ ≫ ρ)).edge = (g.map ρ).edge :=
    congrArg (ρ.app (op ⦋1⦌)) he
  cases k with
  | zero =>
    have hw' := isTruncatedObject_constantConeVertex
      (hw.mono (show ((0 : ℕ) : ℤ) - 2 ≤ -1 by norm_num)) (boundaryLastVertex.{u} n)
    exact hS 0 le_rfl (h.slice _) e trivial (by simpa using hw') u
  | succ j =>
    refine hS j j.le_succ (h.slice _) e
      ((isNConnective_iff_of_edge_eq heg _).2
        (hg.mono (ConnectivityAmbient.shiftedDegree_le_succ j))) ?_ u
    have := isTruncatedObject_constantConeVertex hw (boundaryLastVertex.{u} n)
    convert this using 1
    push_cast
    ring

private theorem extensionProperty_succ (hC : ConnectivityAmbient C) {k : ℕ}
    (hk : ExtensionProperty C k) : ExtensionProperty C (k + 1) := by
  let := hC.quasicategory
  intro E _ ρ h α β g hg w hw u
  obtain ⟨V, hV, hres⟩ := ConnectivityAmbient.isEffectiveEpimorphism_of_shiftedDegree hg
  -- Lift the Čech nerve to `E`.
  have sq : CommSq (SSet.yonedaEquiv.symm g.edge) augmentationEdgeMap ρ V := ⟨by
    rw [augmentationEdgeMap_comp, hV.2, SSet.yonedaEquiv_symm_comp]
    rfl⟩
  have := (rightAnodyneExtensions_augmentationEdgeMap ρ
    ((isRightFibration_iff_rightFibrations ρ).1 h.isRightFibration)).sq_hasLift sq
  let V' : AugmentedSimplicialObjectIn E := sq.lift
  have hV'ρ : V' ≫ ρ = V := sq.fac_right
  have hV'g : augmentationEdgeMap ≫ V' = SSet.yonedaEquiv.symm g.edge := sq.fac_left
  have hres' : IsSimplicialResolution V' := by
    unfold IsSimplicialResolution at hres ⊢
    rw [augmentedSimplicialObjectConeEquiv_apply] at hres ⊢
    exact h.isColimitDiagram _ (by rwa [Category.assoc, hV'ρ])
  refine exists_homMk_comp_eq_of_isIso_nativePrecomposition g ?_ u
  rw [← hV'g]
  refine isIso_nativePrecomposition_augmentation h.exists_isInfinityColimit hres' w fun n ↦ ?_
  -- The degeneracy `x₀ ⟶ xₙ` has a retraction which is a composition of face maps.
  let δ : augmentedZero.{u} ⟶ ordinalIndex n := augmentedZeroIsInitial.to _
  obtain ⟨r, hr⟩ := hC.exists_isNConnective_structureEdge hV hg n
  have hδr : δ ≫ r = 𝟙 _ := augmentedZeroIsInitial.hom_ext _ _
  have hδ : IsNConnective (ConnectivityAmbient.shiftedDegree k) (V.structureEdge δ) := by
    have hcomp := (homMk_structureEdge_comp V δ r)
    have hid : IsIso (homMk (V.structureEdge (δ ≫ r))) := by
      rw [hδr, homMk_structureEdge_id]; infer_instance
    cases k with
    | zero => trivial
    | succ j => exact hC.isNConnective_of_comp_of_succ hcomp hr (isNConnective_of_isIso _ hid _)
  have hs : augmentedEdgeFromZero (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫ V' =
      SSet.yonedaEquiv.symm (V'.structureEdge δ).edge :=
    (yonedaEquiv_symm_structureEdge V' δ).symm
  rw [hs]
  refine isIso_nativePrecomposition_of_boundary (V'.structureEdge δ) (fun u ↦ ?_)
    fun m A B e he u ↦ ?_
  · refine ⟨homMk (V'.structureEdge r) ≫ u, ?_⟩
    rw [← Category.assoc, homMk_structureEdge_comp, hδr, homMk_structureEdge_id, Category.id_comp]
  · let : (simplicialOvercategory (SSet.const w : (∂Δ[m + 1] : SSet.{u}) ⟶ E)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    refine hk (h.slice _) e ((isNConnective_iff_of_edge_eq ?_ _).1 hδ) ?_ u
    · refine Eq.trans ?_ (congrArg (ρ.app (op ⦋1⦌)) he).symm
      rw [← hV'ρ]
      rfl
    · have := isTruncatedObject_constantConeVertex hw (boundaryLastVertex.{u} m)
      convert this using 1
      push_cast
      ring

end

end HigherToposTheory
