module

import HigherToposTheory.Chapter1.RealizationHausdorff

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace RealizationHausdorffExample

private abbrev natVertices : SSet.{0} := (Functor.const _).obj ℕ

/-- The caller has infinitely many nondegenerate vertices. -/
example : Infinite (natVertices.nonDegenerate 0) := by
  let f : ℕ → natVertices.nonDegenerate 0 :=
    fun n ↦ ⟨n, by rw [nonDegenerate_zero]; trivial⟩
  exact Infinite.of_injective f (fun _ _ h ↦ congrArg Subtype.val h)

example : T2Space |natVertices| := t2Space_realization natVertices

end RealizationHausdorffExample
