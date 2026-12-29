module

import HigherToposTheory.Chapter4.RightAnodyneFilteredColimits
import Mathlib.CategoryTheory.Functor.OfSequence

/-! A filtered sequence whose first transition has a nonmonic source map. -/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

namespace RightAnodyneFilteredColimitsExamples

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev terminalEndpoint : point ⟶ (Δ[1] : SSet.{0}) := stdSimplex.δ 0
private abbrev fold : point ⨿ point ⟶ point := coprod.desc (𝟙 point) (𝟙 point)

private def stage : ℕ → Arrow SSet.{0}
  | 0 => Arrow.mk (𝟙 (point ⨿ point))
  | .succ _ => Arrow.mk terminalEndpoint

private def step (n : ℕ) : stage n ⟶ stage (n + 1) :=
  match n with
  | 0 => Arrow.homMk fold (fold ≫ terminalEndpoint) (by
      change fold ≫ terminalEndpoint = 𝟙 _ ≫ (fold ≫ terminalEndpoint)
      simp)
  | .succ _ => 𝟙 _

private def diagram : ℕ ⥤ Arrow SSet.{0} := Functor.ofSequence step

example : ¬ Mono (diagram.map (homOfLE (by decide : 0 ≤ 1))).left := by
  change ¬ Mono fold
  intro h
  have e : (coprod.inl : point ⟶ point ⨿ point) = coprod.inr :=
    (cancel_mono fold).1 (by simp)
  let endpointPair : point ⨿ point ⟶ (Δ[1] : SSet) :=
    coprod.desc terminalEndpoint (stdSimplex.δ 1)
  have eq : terminalEndpoint = stdSimplex.δ 1 := by
    simpa [endpointPair] using congrArg (· ≫ endpointPair) e
  have preimage : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.δ 1 :=
    stdSimplex.map_injective eq
  exact (by decide : SimplexCategory.δ (0 : Fin 2) ≠ SimplexCategory.δ 1) preimage

example : IsRightAnodyne (colimit diagram).hom := by
  apply isRightAnodyne_colimit_of_filtered
  intro n
  cases n with
  | zero =>
    change IsRightAnodyne (𝟙 (point ⨿ point))
    intro X Y p _
    infer_instance
  | succ n =>
    change IsRightAnodyne terminalEndpoint
    exact (isCofinal_iff_isRightAnodyne_of_mono terminalEndpoint).1 isCofinal_terminalEndpoint

end

end RightAnodyneFilteredColimitsExamples
