module

import HigherToposTheory.Chapter5.ConsecutiveCocartesianLifts
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev K : SSet.{0} := Δ[1]
private abbrev B : SSet.{0} := Δ[3]
private abbrev p : K ⊗ B ⟶ B := snd K B
private abbrev longEdge : (Δ[1] : SSet.{0}) ⟶ B := stdSimplex.map (SimplexCategory.diag 3)
private abbrev point := (Δ[0] : SSet.{0})

private theorem productPullback :
    IsPullback (fst K B) p (stdSimplex.isTerminalObj₀.from K)
      (stdSimplex.isTerminalObj₀.from B) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct K B) stdSimplex.isTerminalObj₀

private theorem consecutivePullbacks (i : Fin 3) :
    IsCocartesianFibration (pullback.snd p (consecutiveSimplexEdge i)) := by
  apply (isCocartesianFibration_iff_shared _).2
  exact LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
    ((IsPullback.of_hasPullback p (consecutiveSimplexEdge i)).paste_horiz productPullback)
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal
      (stdSimplex.isTerminalObj₀.from K) stdSimplex.isTerminalObj₀)

private abbrev source : point ⟶ K ⊗ B :=
  lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2) ≫ longEdge)

-- The three consecutive-edge pullback conditions supply a lift of 0 → 3
-- with the prescribed source and the original long edge as projection.
example : ∃ l : (Δ[1] : SSet.{0}) ⟶ K ⊗ B,
    stdSimplex.δ (1 : Fin 2) ≫ l = source ∧ l ≫ p = longEdge ∧ IsCocartesianEdge p l := by
  let hp := isCartesianFibration_of_isPullback productPullback (MarkedSSet.isCartesianFibration_toPoint K)
  let h := hp.isCocartesianFibration_iff_consecutive_pullbacks.2 consecutivePullbacks
  exact ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 h).2 longEdge source (lift_snd _ _)

example {X : SSet.{0}} {q : X ⟶ (Δ[0] : SSet.{0})} (hq : IsCartesianFibration q) :
    IsCocartesianFibration q :=
  hq.isCocartesianFibration_iff_consecutive_pullbacks.2 (fun i ↦ i.elim0)

-- The two tests in the printed triangle argument are precisely its short faces.
example {X : SSet.{0}} {q : X ⟶ (Δ[2] : SSet.{0})} (hq : IsCartesianFibration q)
    (h01 : IsCocartesianFibration (pullback.snd q (stdSimplex.δ (2 : Fin 3))))
    (h12 : IsCocartesianFibration (pullback.snd q (stdSimplex.δ (0 : Fin 3)))) :
    IsCocartesianFibration q := by
  apply hq.isCocartesianFibration_iff_consecutive_pullbacks.2
  intro i
  fin_cases i
  · have e : consecutiveSimplexEdge (0 : Fin 2) = stdSimplex.δ (2 : Fin 3) :=
      congrArg stdSimplex.map (by decide)
    change IsCocartesianFibration (pullback.snd q (consecutiveSimplexEdge (0 : Fin 2)))
    rwa [e]
  · have e : consecutiveSimplexEdge (1 : Fin 2) = stdSimplex.δ (0 : Fin 3) :=
      congrArg stdSimplex.map (by decide)
    change IsCocartesianFibration (pullback.snd q (consecutiveSimplexEdge (1 : Fin 2)))
    rwa [e]
