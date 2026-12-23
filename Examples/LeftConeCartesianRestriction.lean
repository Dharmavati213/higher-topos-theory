module

import HigherToposTheory.Chapter3.LeftConeCartesianRestriction

/-! HTT Proposition 3.3.4.2, (2) ⇔ (3), on a moving Cartesian fibration, and the
final-fiber base change of marked anodyne maps on a generator whose initial
vertex lies over `0`. -/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace LeftConeCartesianRestrictionExamples

noncomputable section

private abbrev s : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
private abbrev t (K : SSet.{0}) : simplicialLeftCone K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The product of an arbitrary left cone with the interval, projected to the cone. -/
private abbrev p (K : SSet.{0}) : pullback s (t K) ⟶ simplicialLeftCone K := pullback.snd s (t K)

private theorem hp (K : SSet.{0}) : IsCartesianFibration (p K) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback s (t K))
    (isCartesianFibration_toPoint Δ[1])

-- (2) ⇔ (3) for the interval family over any left cone.
example (K : SSet.{0}) :
    IsCartesianEquivalence (leftConeRestrictionInclusion (p K) (hp K)) ↔
      absoluteCartesianEquivalences
        (naturalBaseChangeMap (IsPullback.of_hasPullback (p K) (simplicialLeftConeDiagram.app K))
          (hp K)) :=
  isCartesianEquivalence_leftConeRestrictionInclusion_iff (p K) (hp K)

private theorem finalVertexSquare :
    IsPullback (stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}))
      (𝟙 (Δ[1] : SSet.{0})) (stdSimplex.δ (0 : Fin 2)) := by
  have : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0})) := by rw [this]; infer_instance
  exact IsPullback.of_vert_isIso ⟨by
    rw [Category.comp_id, show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]⟩

/-- The final-edge horn generator over `Δ²`, mapped to `Δ¹` by the degeneracy
sending `0, 1 ↦ 0` and `2 ↦ 1`. Only its last vertex lies over `1`. -/
private abbrev b : stdSimplexFinalEdgeMarked.{0} 1 ⟶ sharp.obj Δ[1] :=
  (sharpHomEquiv _ _).symm (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))

example : markedAnodyne ((baseChangeTotal (sharp.map (stdSimplex.δ (0 : Fin 2)))).map
    (Over.homMk (lastHornInclusion 1) : Over.mk (lastHornInclusion 1 ≫ b) ⟶ Over.mk b)) :=
  overTest_markedAnodyne_of_isPullback_final finalVertexSquare (markedAnodyne_lastHornInclusion 1) b

end

end LeftConeCartesianRestrictionExamples
