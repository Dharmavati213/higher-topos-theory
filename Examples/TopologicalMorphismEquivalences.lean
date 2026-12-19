import Examples.StrictOvercategory
import HigherToposTheory.Chapter1.TopologicalMorphismEquivalences

/-! Zero in the one-object topological category of real multiplication has a
homotopy inverse and has no strict right inverse. -/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open StrictSliceTests (oneObject star)

namespace TopologicalMorphismEquivalencesExample

private def zero : homSpace (C := oneObject) star star := (0 : ℝ)

example : IsWeakHomotopyEquivalence (postcomposeHom zero star) ∧
    IsWeakHomotopyEquivalence (precomposeHom zero star) ∧
    ¬ ∃ g : homSpace star star, composePoints zero g = identityPoint star := by
  have joined : Joined (0 : ℝ) 1 :=
    ⟨{ toFun := Subtype.val, continuous_toFun := continuous_subtype_val
       source' := rfl, target' := rfl }⟩
  have h : IsIso (classOf zero) := by
    apply (isIso_classOf_iff_exists_homotopyInverse zero).mpr
    refine ⟨(1 : ℝ), ?_, ?_⟩
    · change Joined ((0 : ℝ) * 1) 1
      rwa [zero_mul]
    · change Joined ((1 : ℝ) * 0) 1
      rwa [mul_zero]
  have criterion := morphismEquivalence_tfae zero
  have post : ∀ z : oneObject, IsWeakHomotopyEquivalence (postcomposeHom zero z) :=
    (criterion.out 1 4).mp h
  have pre : ∀ z : oneObject, IsWeakHomotopyEquivalence (precomposeHom zero z) :=
    (criterion.out 1 6).mp h
  refine ⟨post star, pre star, ?_⟩
  rintro ⟨g, hg⟩
  change (0 : ℝ) * (show ℝ from g) = 1 at hg
  exact zero_ne_one ((zero_mul _).symm.trans hg)

end TopologicalMorphismEquivalencesExample
