module

import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import HigherToposTheory.Chapter4.SmoothCovariantFiberEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

open CategoryTheory Limits HomotopicalAlgebra LeanFormalizations.Quasicategories
open MorphismProperty SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

namespace Examples.SmoothCovariantFiberEquivalence

private abbrev point := (Δ[0] : SSet.{0})
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev collapse : interval ⟶ point := stdSimplex.isTerminalObj₀.from _
private abbrev f : Over.mk collapse ⟶ Over.mk (𝟙 point) := Over.homMk collapse (by simp)

/-- The interval collapse is detected on strict fibers even though its domain
projection is smooth and fails to be a left fibration. -/
example : covariantHEquivalences point f ∧ ¬ IsLeftFibration collapse := by
  let : point.KanComplex := kanComplex_standardPoint
  refine ⟨?_, fun h ↦ ?_⟩
  · have hs : IsSmooth collapse := by
      let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
      have he : collapse = terminal.from interval ≫ e.hom :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [he]
      exact (isSmooth_terminal_from interval).comp (isSmooth_of_isIso e.hom)
    apply (covariantHEquivalences_iff_geometric_vertexFibers_of_smooth f hs
      (isSmooth_of_isIso (𝟙 point))).2
    intro c
    let v := (SSet.const c : point ⟶ point)
    have hv : v = 𝟙 point := stdSimplex.isTerminalObj₀.hom_ext _ _
    let : IsIso v := hv.symm ▸ (inferInstance : IsIso (𝟙 point))
    have hGeo := simplicialGeometricWeakEquivalences_of_isCofinal
      (isCofinal_stdSimplexOne_toPoint collapse)
    change simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (pullback.fst (𝟙 point) v)]
    rw [show ((Over.pullback v).map f).left ≫ pullback.fst (𝟙 point) v =
        pullback.fst collapse v ≫ collapse by simp [Over.pullback_map_left]]
    exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso _ _).2 hGeo
  · let : Fibration collapse := fibration_of_leftFibrations_of_kanComplex _
      ((isLeftFibration_iff_leftFibrations _).1 h)
    exact not_kanComplex_stdSimplex_one (isFibrant_of_fibration collapse)

end Examples.SmoothCovariantFiberEquivalence
