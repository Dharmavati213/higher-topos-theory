module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.BifibrationProjectionSmooth
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
A bifibration with a walking-isomorphism fiber over the product of the interval
and the middle horn. The two fiber vertices give a nonmonic bifibration. The
first projection still takes the terminal endpoint inclusion to a right anodyne
map by pullback.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open scoped MonoidalCategory Simplicial

namespace BifibrationProjectionSmoothExamples

noncomputable section

private abbrev S : SSet.{0} := Δ[1]
private abbrev T : SSet.{0} := Λ[2, 1]
private abbrev I : SSet.{0} := coherentIso
private abbrev B : SSet.{0} := S ⊗ T
private abbrev p : I ⊗ B ⟶ B := snd I B
private abbrev endpoint : (Δ[0] : SSet.{0}) ⟶ S := stdSimplex.δ 0

private theorem projection_lifts : (monomorphisms SSet.{0}).rlp p :=
  (monomorphisms SSet.{0}).rlp.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct I B) terminalIsTerminal)
    coherentIso.rlp_terminal_from

private theorem projection_bifibration : IsBifibration p := by
  refine ⟨?_, fun n _ _ sq _ ↦ ?_, fun n _ _ sq _ ↦ ?_⟩
  · rw [innerFibration_iff]
    rintro _ _ _ @⟨n, i, h₀, h₁⟩
    exact projection_lifts (horn (n + 2) i).ι inferInstance
  · exact (projection_lifts (horn (n + 1) 0).ι inferInstance).sq_hasLift sq
  · exact (projection_lifts (horn (n + 1) (Fin.last (n + 1))).ι inferInstance).sq_hasLift sq

private def sheet (x : I _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ I ⊗ B :=
  lift (SSet.const x) (lift endpoint (SSet.const (innerHornTwoOneVertex 1)))

private theorem projection_not_mono : ¬ Mono p := by
  intro hp
  have h : sheet coherentIso.x₀ = sheet coherentIso.x₁ :=
    (cancel_mono p).1 (by simp [sheet, p])
  have hconst : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{0}) ⟶ I) =
      SSet.const coherentIso.x₁ := by
    simpa [sheet] using congrArg (· ≫ fst I B) h
  have hx : coherentIso.x₀ = coherentIso.x₁ := by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hconst
  exact (by decide : WalkingIso.zero ≠ WalkingIso.one)
    (congrArg (fun x : I _⦋0⦌ ↦ ComposableArrows.left x) hx)

example : ¬ T.Quasicategory ∧ ¬ Mono p ∧
    let i : Over.mk endpoint ⟶ Over.mk (𝟙 S) := Over.homMk endpoint (Category.comp_id _)
    IsRightAnodyne ((Over.pullback (p ≫ fst S T)).map i).left := by
  refine ⟨not_quasicategory_horn_two_one, projection_not_mono, ?_⟩
  intro i
  have hi : IsRightAnodyne i.left :=
    (isCofinal_iff_isRightAnodyne_of_mono endpoint).1 isCofinal_terminalEndpoint
  exact projection_bifibration.isSmooth_fst i hi

end

end BifibrationProjectionSmoothExamples
