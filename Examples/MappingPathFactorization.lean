module

import HigherToposTheory.Chapter1.MappingPathFactorization
import Mathlib.Topology.Algebra.Order.Field

/-! Translation of the real line tests the mapping-path factorization.
The zero source point can be paired with the path from one to two,
whose endpoint differs from the constant-path endpoint. -/

open CategoryTheory HigherToposTheory HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen unitInterval Topology

namespace MappingPathFactorizationExamples

private abbrev line := TopCat.of ℝ

private abbrev translation : line ⟶ line :=
  (TopCat.isoOfHomeo (X := line) (Y := line) (show ℝ ≃ₜ ℝ from Homeomorph.addRight 1)).hom

private def pathPoint : mappingPathSpace translation :=
  ⟨(0, ⟨fun t : I ↦ 1 + t.val, continuous_const.add continuous_subtype_val⟩), by
    change (1 : ℝ) + 0 = 0 + 1
    norm_num⟩

example : mappingPathEnd translation pathPoint = (2 : ℝ) := by
  rw [mappingPathEnd_apply]
  change (1 : ℝ) + 1 = 2
  norm_num

example : mappingPathEnd translation (mappingPathIncl translation 0) = (1 : ℝ) := by
  rw [mappingPathEnd_apply, mappingPathIncl_apply]
  change (0 : ℝ) + 1 = 1
  norm_num

example : Fibration (TopCat.toSSet.map (mappingPathEnd translation)) :=
  fibration_singular_mappingPathEnd translation

example : HasLiftingProperty (toTop.map (SSet.boundary.{0} 1).ι) (mappingPathEnd translation) :=
  mappingPathEnd_hasLiftingProperty translation (isWeakHomotopyEquivalence_of_isIso translation) _

end MappingPathFactorizationExamples
