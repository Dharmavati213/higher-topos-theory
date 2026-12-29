module

import HigherToposTheory.Chapter4.RightAnodyneContravariantCofibration

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial

namespace Examples.RightAnodyneContravariantCofibration

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev terminalEndpoint : (Δ[0] : SSet.{0}) ⟶ interval := stdSimplex.δ 0
private abbrev collapse : interval ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The terminal endpoint inclusion is a contravariant trivial cofibration
even when the subsequent base collapses the interval. -/
example : (contravariantCofibrations (Δ[0] : SSet.{0}) ⊓ contravariantHEquivalences Δ[0])
    (Over.homMk terminalEndpoint rfl : Over.mk (terminalEndpoint ≫ collapse) ⟶
      Over.mk collapse) :=
  (isRightAnodyne_iff_contravariantTrivialCofibration_over_every_base terminalEndpoint).1
    ((isCofinal_iff_isRightAnodyne_of_mono terminalEndpoint).1 isCofinal_terminalEndpoint)
    Δ[0] collapse

/-- The collapse passes the contravariant equivalence test over its target
but fails the cofibration test. -/
example :
    let f : Over.mk collapse ⟶ Over.mk (𝟙 (Δ[0] : SSet.{0})) :=
      Over.homMk collapse (Category.comp_id collapse)
    contravariantHEquivalences Δ[0] f ∧ ¬ contravariantCofibrations Δ[0] f := by
  refine ⟨(isCofinal_iff_contravariantHEquivalence_over_target collapse).1
    (isCofinal_stdSimplexOne_toPoint collapse), fun h => ?_⟩
  let : Mono collapse := (contravariantCofibrations_iff _).1 h
  have hEndpoints : terminalEndpoint = stdSimplex.δ 1 :=
    (cancel_mono collapse).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (by decide : SimplexCategory.δ (0 : Fin 2) ≠ SimplexCategory.δ 1)
    (stdSimplex.map_injective hEndpoints)

end Examples.RightAnodyneContravariantCofibration
