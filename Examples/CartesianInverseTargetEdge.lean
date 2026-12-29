module

import HigherToposTheory.Chapter3.CartesianInverseTargetEdge
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

namespace CartesianInverseTargetEdgeExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev walk := coherentIso.{0}
private abbrev baseVertex : (Δ[0] : SSet.{0}) ⟶ interval := stdSimplex.δ (0 : Fin 2)
private noncomputable abbrev projection : interval ⊗ walk ⟶ interval := fst _ _

private noncomputable def sectionMap : interval ⟶ interval ⊗ walk :=
  lift (𝟙 interval) (SSet.const coherentIso.x₀)

private noncomputable def targetVertex : (Δ[0] : SSet.{0}) ⟶ interval ⊗ walk :=
  lift baseVertex (SSet.const coherentIso.x₁)

private theorem sectionMap_projection : sectionMap ≫ projection = 𝟙 interval :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem targetVertex_outside_image (x : (Δ[0] : SSet.{0}) ⟶ interval) :
    x ≫ sectionMap ≠ targetVertex := by
  intro h
  have hw := congrArg (· ≫ snd interval walk) h
  rw [Category.assoc, sectionMap, targetVertex, CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.lift_snd, SSet.comp_const] at hw
  have hv := congrArg (fun g : (Δ[0] : SSet.{0}) ⟶ walk ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv g).obj 0)) hw
  rw [yonedaEquiv_const, yonedaEquiv_const] at hv
  exact Bool.false_ne_true hv

-- The comparison is a section through the first walking-isomorphism vertex. The target
-- is the other vertex over the terminal endpoint of the nonterminal base.
example :
    (∀ x : (Δ[0] : SSet.{0}) ⟶ interval, x ≫ sectionMap ≠ targetVertex) ∧
    ∃ ε : (Δ[1] : SSet.{0}) ⟶ interval ⊗ walk,
      IsCartesianEdge projection ε ∧
      stdSimplex.δ (1 : Fin 2) ≫ ε = baseVertex ≫ sectionMap ∧
      stdSimplex.δ (0 : Fin 2) ≫ ε = targetVertex ∧
      ε ≫ projection = stdSimplex.σ (0 : Fin 1) ≫ baseVertex := by
  have hRight : IsRightFibration projection := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  have hq := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge projection).1 hRight |>.1
  have : InnerFibration projection := hq.innerFibration
  have : InnerFibration (pullback.snd (𝟙 interval) baseVertex) :=
    (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  have : (pullback (𝟙 interval) baseVertex).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (𝟙 interval) baseVertex)
  have : (pullback projection baseVertex).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd projection baseVertex)
  have hProjection : categoricalEquivalences (pullback.snd projection baseVertex) :=
    categoricalEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{0}).rlp.of_isPullback (IsPullback.of_hasPullback projection baseVertex)
        (coherentIso.rlp_cylinder_fst interval))
  have hFiberMap : categoricalEquivalences (baseChangeMap sectionMap_projection baseVertex) := by
    apply categoricalEquivalences.of_postcomp _ _ hProjection
    rw [baseChangeMap_snd]
    exact categoricalEquivalences.of_isIso _
  have hEss := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1
    hFiberMap).1
  have hy : targetVertex ≫ projection = baseVertex := CartesianMonoidalCategory.lift_fst _ _
  obtain ⟨x, ε, hx, hε, hSource, hTarget, hBase⟩ :=
    hq.exists_vertical_cartesian_edge_of_fiber_essSurj sectionMap_projection hy hEss
  rw [Category.comp_id] at hx
  subst x
  exact ⟨targetVertex_outside_image, ε, hε, hSource, hTarget, hBase⟩

end CartesianInverseTargetEdgeExamples
