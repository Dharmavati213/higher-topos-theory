module

import HigherToposTheory.Chapter5.FilteredTopologicalCategoryComparison
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
The multiplicative monoid of natural numbers gives a category with one
object and distinct parallel arrows. Zero equalizes all parallel arrows.
We place the object in universe 1 and the arrows in universe 0, then use
both directions of the discrete enrichment comparison and pass to the
homotopy category. The empty category fails both filteredness predicates.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory

namespace FilteredTopologicalCategoryComparisonExamples
noncomputable section

attribute [local instance] CategoryTheory.uliftCategory

private abbrev Objects := ULift.{1} (SingleObj ℕ)

private abbrev star : Objects := ULift.up (SingleObj.star ℕ)

private theorem ordinaryFiltered : CategoryTheory.IsFiltered Objects where
  cocone_objs x y := ⟨star, (1 : ℕ), (1 : ℕ), trivial⟩
  cocone_maps x y f g := ⟨star, (0 : ℕ), by
    change 0 * (f : ℕ) = 0 * (g : ℕ)
    simp⟩
  nonempty := ⟨star⟩

private abbrev T : TopologicalCategory.{0, 1} := discreteTopologicalCategory Objects

private theorem topologicallyFiltered : T.IsFiltered :=
  (isFiltered_discreteTopologicalCategory_iff Objects).mpr ordinaryFiltered

private def oneArrow : star ⟶ star := (1 : ℕ)
private def twoArrow : star ⟶ star := (2 : ℕ)

example : ∃ (z : Objects) (g : star ⟶ z), oneArrow ≫ g = twoArrow ≫ g := by
  let := (isFiltered_discreteTopologicalCategory_iff Objects).mp topologicallyFiltered
  exact IsFilteredOrEmpty.cocone_maps oneArrow twoArrow

private def one : homSpace (C := T) star star := oneArrow
private def two : homSpace (C := T) star star := twoArrow

example : classOf one ≠ classOf two ∧
    ∃ (z : HomotopyCategory T) (g : toHo star ⟶ z), classOf one ≫ g = classOf two ≫ g := by
  constructor
  · intro h
    have heq := (discreteClassEquiv Objects star star).injective h
    exact (by decide : (1 : ℕ) ≠ 2) heq
  · let := topologicallyFiltered.isFiltered_homotopyCategory
    exact IsFilteredOrEmpty.cocone_maps (classOf one) (classOf two)

example : ¬ (discreteTopologicalCategory (Discrete Empty)).IsFiltered := by
  intro h
  obtain ⟨x⟩ := h.nonempty
  exact x.as.elim

example : ¬ CategoryTheory.IsFiltered (Discrete Empty) := by
  intro h
  have hT := (isFiltered_discreteTopologicalCategory_iff (Discrete Empty)).mpr h
  obtain ⟨x⟩ := hT.nonempty
  exact x.as.elim

end

end FilteredTopologicalCategoryComparisonExamples
