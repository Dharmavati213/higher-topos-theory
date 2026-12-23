module

import HigherToposTheory.Chapter4.LeftConeCofinalReduction

/-! The nerve reduction in the proof of HTT Proposition 3.3.4.2, (1) ⇔ (2),
along the non-invertible left cofinal inclusion `{0} ⊆ Δ¹` of the initial
vertex, for the interval family over the left cone `(Δ¹)◁`. -/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace LeftConeCofinalReductionExamples

noncomputable section

private abbrev s : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
private abbrev t : simplicialLeftCone (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The product of `(Δ¹)◁` with the interval, projected to the cone. -/
private abbrev p : pullback s t ⟶ simplicialLeftCone (Δ[1] : SSet.{0}) := pullback.snd s t

private theorem hp : IsCartesianFibration p :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback s t)
    (isCartesianFibration_toPoint Δ[1])

private abbrev g : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

-- Condition (3) for `p` over `(Δ¹)◁` is equivalent to condition (3) for its
-- base change to `(Δ⁰)◁`.
example :
    absoluteCartesianEquivalences
        (naturalBaseChangeMap (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app _)) hp) ↔
      absoluteCartesianEquivalences
        (naturalBaseChangeMap
          (IsPullback.of_hasPullback (pullback.snd p (simplicialLeftConeFunctor.map g))
            (simplicialLeftConeDiagram.app _))
          (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)) :=
  absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal g isLeftCofinal_initialEndpoint
    p hp (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _)

-- Every map of left cones is left cofinal.
example : IsLeftCofinal (simplicialLeftConeFunctor.map g) :=
  isLeftCofinal_simplicialLeftConeFunctor_map g

end

end LeftConeCofinalReductionExamples
