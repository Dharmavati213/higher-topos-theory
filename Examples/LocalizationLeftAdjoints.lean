module

import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Killing the edge of the walking arrow

The reflection to the local objects collapses the original walking arrow
to its target. The original edge moves between distinct vertices before
localization.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.LocalizationLeftAdjoints
open scoped Simplicial

namespace LocalizationLeftAdjointsExamples

private abbrev interval : SSet.{0} := Δ[1]
private abbrev botVertex : interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev topVertex : interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev arrows : Unit → (interval ⟶ interval) := fun _ ↦ 𝟙 _

private abbrev originalEdge := Edge.mk' (SSet.yonedaEquiv (𝟙 interval))

private theorem top_isLocal : IsLocal arrows topVertex := by
  intro j
  let : InnerFibration (𝟙 interval) := (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  have h : IsCocartesianEdge (𝟙 interval) (SSet.yonedaEquiv.symm originalEdge.edge) := by
    apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    intro n d c sq _
    exact ⟨⟨c, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id _⟩⟩
  exact isIso_enrichedHomPrecompose_of_cocartesianEdge (𝟙 interval) originalEdge
    (by change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 interval)) ≫ _ = _; simp)
    h rfl

private abbrev localTop : (localObjects arrows : SSet.{0}) _⦋0⦌ :=
  ⟨topVertex, (mem_fullSubcategory_obj_zero _ _).2 top_isLocal⟩

private noncomputable def collapse : interval ⟶ (localObjects arrows : SSet.{0}) :=
  SSet.const localTop

private abbrev maximum : interval ⊗ interval ⟶ interval := LeftExtensionCylinder.maxInterval

private theorem maximum_start : (SSet.ι₀ : interval ⟶ interval ⊗ interval) ≫ maximum = 𝟙 _ := by
  ext ⟨⟨n⟩⟩ t i
  change (max (t i) 0).val = (t i).val
  exact congrArg Fin.val (max_eq_left (Fin.zero_le _))

private theorem maximum_finish :
    (SSet.ι₁ : interval ⟶ interval ⊗ interval) ≫ maximum = collapse ≫ inclusion arrows := by
  ext ⟨⟨n⟩⟩ t i
  change (max (t i) 1).val = (1 : Fin 2).val
  exact congrArg Fin.val (max_eq_right (Fin.le_last _))

private noncomputable def collapseUnit : AdjunctionUnitTransformation collapse (inclusion arrows) :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder maximum maximum_start maximum_finish

private theorem unit_bot : (collapseUnit.component botVertex).edge = originalEdge.edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [collapseUnit.component_yoneda]
  change IntervalCorrespondence.intervalEdge botVertex ≫ maximum =
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 interval))
  rw [Equiv.symm_apply_apply]
  ext ⟨⟨n⟩⟩ t i
  change (max 0 (t i)).val = _
  exact congrArg Fin.val (max_eq_right (Fin.zero_le _))

private theorem unit_top : collapseUnit.component topVertex = Edge.id topVertex := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [collapseUnit.component_yoneda]
  ext ⟨⟨n⟩⟩ t i
  change (max 1 (t i)).val = (1 : Fin 2).val
  exact congrArg Fin.val (max_eq_left (Fin.le_last _))

private theorem preHom_mk'_iff {a b : interval _⦋0⦌} (e : interval.Edge a b)
    (z : interval _⦋0⦌) :
    IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge (Edge.mk' e.edge))
      (eVertex interval z)) ↔
    IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e) (eVertex interval z)) := by
  obtain ⟨t, h₀, h₁⟩ := e
  subst a b
  rfl

private theorem collapse_adjunction : IsQuasicategoryLeftAdjoint collapse (inclusion arrows) := by
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
  refine ⟨collapseUnit, (unit_iff_isIso_preHom (isFullyFaithful_fullSubcategory_ι _) _).2 ?_⟩
  intro x y
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j
  · change IsIso (eHomWhiskerRight _ (eEdge (collapseUnit.component botVertex)) _)
    apply (preHom_mk'_iff (collapseUnit.component botVertex) y.val).1
    rw [unit_bot]
    exact ((mem_fullSubcategory_obj_zero _ _).1 y.property) ()
  · change IsIso (eHomWhiskerRight _ (eEdge (collapseUnit.component topVertex)) _)
    rw [unit_top]
    have hId : IsIso (eEdge (Edge.id topVertex)) := (isIso_eEdge_iff _).2 (by
      rw [HomotopyCategory.homMk_id]
      infer_instance)
    exact @isIso_preHom _ _ _ _ (eEdge (Edge.id topVertex)) hId (eVertex interval y.val)

example : botVertex ≠ topVertex ∧
    collapse.app (op ⦋0⦌) botVertex = collapse.app (op ⦋0⦌) topVertex := by
  refine ⟨fun h ↦ Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective h), rfl⟩

example : Inverts arrows collapse :=
  inverts_of_reflection collapse_adjunction

example :
    SimplicialMap.IsFullyFaithful (precomposition collapse_adjunction (D := interval)) ∧
      precomposition collapse_adjunction (D := interval) ≫
        (AdjointFunctorCategories.FunLeft interval interval).ι =
          (AdjointFunctorCategories.FunLeft (localObjects arrows : SSet.{0}) interval).ι ≫
            (MonoidalClosed.pre collapse).app interval :=
  ⟨precomposition_isFullyFaithful collapse_adjunction, precomposition_ι collapse_adjunction⟩

example :
    (mapHomotopyCategory (precomposition collapse_adjunction (D := (localObjects arrows : SSet.{0})))).essImage
      (HomotopyCategory.mk (leftAdjointVertex collapse collapse_adjunction)) := by
  apply (mem_essImage_precomposition_iff collapse_adjunction _).2
  simpa only [leftFunctor, leftAdjointVertex, Equiv.symm_apply_apply] using
    inverts_of_reflection collapse_adjunction

end LocalizationLeftAdjointsExamples
