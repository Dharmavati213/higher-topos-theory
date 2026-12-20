module

import HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-! The identity projection of the standard interval has both of its literal
fibers, and its forward edge supplies a nondegenerate Cartesian component. -/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd tensorProductIsBinaryProduct)
open scoped Simplicial MonoidalCategory

namespace CartesianCorrespondenceRepresentabilityExamples

private abbrev interval : SSet.{0} := Δ[1]
private abbrev projection : interval ⟶ interval := 𝟙 interval

example : Nonempty (CartesianCorrespondenceRepresentation projection) :=
  nonempty_cartesianCorrespondenceRepresentation_of_isCartesianFibration projection
    (isCartesianFibration_of_isIso projection)

example (R : CartesianCorrespondenceRepresentation projection)
    (d : (correspondenceTargetFiber projection) _⦋0⦌) :
    ∃ (f : interval ⟶ interval), f ≫ projection = 𝟙 interval ∧
      f.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (correspondenceTargetInclusion projection).app (Opposite.op ⦋0⦌) d ∧
      IsCartesianEdge projection f := by
  let : InnerFibration projection := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact (isCartesianFibration_iff_exists_forward_cartesianEdge projection).1
    (isCartesianFibration_of_cartesianCorrespondenceRepresentation projection R) d

noncomputable section

private abbrev productProjection : interval ⊗ interval ⟶ interval := snd _ _

private theorem product_isCartesian : IsCartesianFibration productProjection := by
  apply isCartesianFibration_of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct interval interval) stdSimplex.isTerminalObj₀)
  exact MarkedSSet.isCartesianFibration_toPoint _

private def targetLine : interval ⟶ correspondenceTargetFiber productProjection :=
  let point := stdSimplex.isTerminalObj₀.from interval
  pullback.lift (lift (𝟙 interval) (point ≫ stdSimplex.δ (0 : Fin 2))) point (lift_snd _ _)

private theorem targetLine_first :
    targetLine ≫ correspondenceTargetInclusion productProjection ≫ fst interval interval = 𝟙 interval := by
  rw [← Category.assoc]
  change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ fst _ _ = _
  rw [pullback.lift_fst, lift_fst]

/-- The product correspondence has two different vertices in the strict final
fiber, and its enriched representation recovers a forward Cartesian lift to
the second of them. -/
example : ∃ d₀ d₁ : (correspondenceTargetFiber productProjection) _⦋0⦌, d₀ ≠ d₁ ∧
    ∃ f : interval ⟶ interval ⊗ interval, f ≫ productProjection = 𝟙 interval ∧
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (correspondenceTargetInclusion productProjection).app (op ⦋0⦌) d₁ ∧
      IsCartesianEdge productProjection f := by
  let d (i : Fin 2) := targetLine.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)
  have hd : d 0 ≠ d 1 := by
    intro h
    have h' := congrArg
      ((correspondenceTargetInclusion productProjection ≫ fst interval interval).app (op ⦋0⦌)) h
    change ((targetLine ≫ correspondenceTargetInclusion productProjection ≫ fst interval interval).app
      (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) =
      ((targetLine ≫ correspondenceTargetInclusion productProjection ≫ fst interval interval).app
        (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1) at h'
    rw [targetLine_first] at h'
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h')
  let : InnerFibration productProjection := product_isCartesian.1
  have criterion := isCartesianFibration_iff_nonempty_cartesianCorrespondenceRepresentation productProjection
  obtain ⟨R⟩ := criterion.1 product_isCartesian
  exact ⟨d 0, d 1, hd, (isCartesianFibration_iff_exists_forward_cartesianEdge productProjection).1
    (criterion.2 ⟨R⟩) (d 1)⟩

end

end CartesianCorrespondenceRepresentabilityExamples
