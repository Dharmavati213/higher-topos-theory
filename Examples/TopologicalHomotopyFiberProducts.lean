import HigherToposTheory.Chapter2.TopologicalHomotopyFiberProducts

/-! The maps from a point to 0 and 1 in the real line have an empty strict
fiber. Their path-space model contains the inclusion of the unit interval. -/

open HigherToposTheory
open scoped Topology

namespace TopologicalHomotopyFiberProductExamples

private def atZero : C(Unit, ℝ) := ContinuousMap.const _ 0

private def atOne : C(Unit, ℝ) := ContinuousMap.const _ 1

example : IsEmpty {q : Unit × Unit // atZero q.1 = atOne q.2} :=
  ⟨fun q ↦ zero_ne_one q.property⟩

example : Nonempty (PathSpacePullback atZero atOne) :=
  ⟨⟨((), (), ⟨Subtype.val, continuous_subtype_val⟩), rfl, rfl⟩⟩

end TopologicalHomotopyFiberProductExamples
