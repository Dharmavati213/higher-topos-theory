module

import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Category.ULift

/-!
The chain of three objects is placed in object universe 1 and keeps its
ordinary homs in universe 0. Its composable nonidentity arrows compute
the same composite in the discrete enrichment and in its path-component
category. On the Euclidean circle a Boolean-valued map takes the same value
at the two opposite points.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory

namespace DiscreteTopologicalCategoryTests

noncomputable section

attribute [local instance] CategoryTheory.uliftCategory

private abbrev Objects := ULift.{1} (Fin 3)

private abbrev a : Objects := ULift.up 0
private abbrev b : Objects := ULift.up 1
private abbrev c : Objects := ULift.up 2

private def f : a ⟶ b := homOfLE (by decide : (0 : Fin 3) ≤ 1)
private def g : b ⟶ c := homOfLE (by decide : (1 : Fin 3) ≤ 2)
private def h : a ⟶ c := homOfLE (by decide : (0 : Fin 3) ≤ 2)

private abbrev T : TopologicalCategory.{0, 1} := discreteTopologicalCategory Objects

example : a ≠ b := by decide

example : composePoints (C := T) (x := a) (y := b) (z := c) f g = h := by
  rw [discrete_composePoints]
  exact Subsingleton.elim (α := a ⟶ c) _ _

example :
    (discreteHomotopyCategoryEquivalence Objects).functor.map f ≫
      (discreteHomotopyCategoryEquivalence Objects).functor.map g =
        classOf (C := T) (x := a) (y := c) h := by
  rw [← Functor.map_comp, show f ≫ g = h from Subsingleton.elim _ _,
    discreteHomotopyCategoryEquivalence_functor_map]

example :
    (discreteHomotopyCategoryEquivalence Objects).inverse.map
      (classOf (C := T) (x := a) (y := c) h) = h := by
  exact discreteHomotopyCategoryEquivalence_inverse_map_classOf Objects h

private def east : PositiveUnitSphere 0 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    norm_num [EuclideanSpace.single, PiLp.norm_single]⟩

private def west : PositiveUnitSphere 0 :=
  ⟨EuclideanSpace.single 0 (-1), by
    rw [mem_sphere_zero_iff_norm]
    norm_num [EuclideanSpace.single, PiLp.norm_single]⟩

example : east ≠ west := by
  intro h
  have hCoord := congrArg (fun p : PositiveUnitSphere 0 ↦ (p : EuclideanSpace ℝ (Fin 2)) 0) h
  norm_num [east, west, EuclideanSpace.single] at hCoord

example (k : C(PositiveUnitSphere 0, Bool)) :
    k = ContinuousMap.const _ (k east) ∧ k east = k west := by
  obtain ⟨_, rfl⟩ := positiveUnitSphere_map_eq_const 0 k
  exact ⟨rfl, rfl⟩

private def circleMap : C(PositiveUnitSphere 0, homSpace (C := T) a b) :=
  ContinuousMap.const _ f

example :
    ((postcomposeHom (C := T) (identityPoint b) a).comp circleMap) = circleMap ∧
      ((postcomposeHom (C := T) (identityPoint b) a).comp circleMap).Nullhomotopic := by
  refine ⟨?_, positiveUnitSphere_postcompose_identityPoint_nullhomotopic (C := T) a b 0 circleMap⟩
  exact (congrArg (fun k : C(homSpace (C := T) a b, homSpace (C := T) a b) ↦ k.comp circleMap)
    (postcomposeHom_identityPoint (C := T) a b)).trans (ContinuousMap.id_comp circleMap)

end

end DiscreteTopologicalCategoryTests
