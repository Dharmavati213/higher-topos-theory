module

import HigherToposTheory.Chapter2.CovariantQuillenBaseChange

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace CovariantQuillenBaseChangeExamples

private abbrev interval := (Δ[1] : SSet.{u})

private abbrev triangle := (Δ[2] : SSet.{u})

private abbrev face : interval.{u} ⟶ triangle.{u} := stdSimplex.δ (2 : Fin 3)

private abbrev overInterval := Over.mk (𝟙 interval.{u})

private abbrev firstHorn :
    Over.mk ((horn 1 (0 : Fin 2)).ι ≫ 𝟙 interval.{u}) ⟶ overInterval.{u} :=
  Over.homMk (horn 1 (0 : Fin 2)).ι rfl

private abbrev pushedInterval := (Over.map face.{u}).obj overInterval.{u}

private noncomputable abbrev faceUnit := ((Over.mapPullbackAdj face.{u}).unit.app overInterval.{u}).left

/-- Postcomposition along the proper face from vertices zero to one sends
the first horn to a trivial cofibration over the triangle. The pushed
interval retains its two distinct base vertices, and the unit into its
strict pullback has the indicated first and second projections. -/
example : ∃ (M : ModelCategory (Over interval.{u})) (N : ModelCategory (Over triangle.{u})),
    letI := M; letI := N
    trivialCofibrations (Over triangle.{u}) ((Over.map face.{u}).map firstHorn.{u}) ∧
    pushedInterval.{u}.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      pushedInterval.{u}.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) ∧
    faceUnit.{u} ≫ pullback.fst pushedInterval.{u}.hom face.{u} = 𝟙 interval.{u} ∧
    faceUnit.{u} ≫ pullback.snd pushedInterval.{u}.hom face.{u} = 𝟙 interval.{u} := by
  obtain ⟨M, N, hC, hW, _, _, _, _, adj⟩ := exists_covariantQuillenAdjunction face.{u}
  let := M
  let := N
  have hHorn : trivialCofibrations (Over interval.{u}) firstHorn.{u} := by
    rw [trivialCofibrations, hC, hW]
    exact covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne firstHorn.{u}
      (fun _ _ _ q ↦ q 0 0 (by decide))
  refine ⟨M, N, adj.map_trivialCofibration _ hHorn, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg stdSimplex.obj₀Equiv h
    change (0 : Fin 3) = 1 at h'
    contradiction
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

end CovariantQuillenBaseChangeExamples
