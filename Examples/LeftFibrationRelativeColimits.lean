module

import HigherToposTheory.Chapter4.LeftFibrationRelativeColimits
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-! The first sheet of the two-sheeted projection over `Δ[2]` gives a relative
colimit cone on the edge `Δ[1]`. The projection is a left fibration with two
distinct lifts of the first vertex. -/

open CategoryTheory HomotopicalAlgebra Limits Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories (kanFibrations_eq_left_inf_right leftFibrations)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev base : SSet.{0} := Δ[2]
private abbrev sheets : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev projection : base ⨯ sheets ⟶ base := prod.fst

private theorem projection_leftFibrations : leftFibrations projection := by
  let T : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
  let hT : IsTerminal T := Functor.isTerminalConst _ Types.isTerminalPUnit
  let t : sheets ⟶ T := SSet.const PUnit.unit
  let j := hT.uniqueUpToIso terminalIsTerminal
  have ht : fibrations SSet.{0} t := (HomotopicalAlgebra.fibration_iff _).1 (SSet.fibration_of_const t)
  rw [kanFibrations_eq_left_inf_right] at ht
  have h : leftFibrations (terminal.from sheets) := by
    rw [show terminal.from sheets = t ≫ j.hom from terminalIsTerminal.hom_ext _ _]
    exact leftFibrations.comp_mem _ _ ht.1 (MorphismProperty.of_isIso _ _)
  exact leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' base sheets).flip h

private def triangleCone : simplicialJoin (Δ[1] : SSet.{0}) Δ[0] ⟶ base ⨯ sheets :=
  prod.lift (simplicialJoinStdIso 1 0).hom (SSet.const (0 : Fin 2))

private theorem projection_not_mono : ¬ Mono projection := by
  intro hMono
  let v : (Δ[0] : SSet.{0}) ⟶ base := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let v₀ := prod.lift v (SSet.const (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ sheets)
  let v₁ := prod.lift v (SSet.const (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ sheets)
  have he : v₀ = v₁ := (cancel_mono projection).1 (by simp [v₀, v₁, projection])
  have h := congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ prod.snd)) he
  exact (by decide : (0 : Fin 2) ≠ 1) (by
    simpa only [v₀, v₁, prod.lift_snd, SSet.yonedaEquiv_const] using h)

example : IsRelativeColimitDiagram projection triangleCone ∧ ¬ Mono projection := by
  refine ⟨?_, projection_not_mono⟩
  exact isRelativeColimitDiagram_of_leftFibrations projection projection_leftFibrations
    (isWeaklyContractible_stdSimplex ⦋1⦌) triangleCone
