module

import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-! The two constant edge diagrams in the two-point simplicial set lift the
same specified colimit cone from the point to distinct colimit cones. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open HigherToposTheory
open LeanFormalizations.Quasicategories (kanFibrations_eq_left_inf_right leftFibrations)
open scoped Simplicial SSet.modelCategoryQuillen

private abbrev base : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev sheets : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev projection : sheets ⟶ base := SSet.const PUnit.unit

private theorem projection_leftFibrations : leftFibrations projection := by
  have h : fibrations SSet.{0} projection :=
    (HomotopicalAlgebra.fibration_iff _).1 (SSet.fibration_of_const projection)
  rw [kanFibrations_eq_left_inf_right] at h
  exact h.1

private abbrev sourceDiagram (b : Fin 2) : (Δ[1] : SSet.{0}) ⟶ sheets := SSet.const b

private noncomputable abbrev baseCone : simplicialJoin (Δ[1] : SSet.{0}) Δ[0] ⟶ base := SSet.const PUnit.unit

private theorem baseCone_isColimit : IsColimitDiagram baseCone := by
  let hT : IsTerminal base := Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hT (𝟙 base) baseCone).1
    (isRelativeColimitDiagram_of_leftFibrations _ (MorphismProperty.of_isIso _ _)
      (isWeaklyContractible_stdSimplex ⦋1⦌) baseCone)

example :
    ∃ first second : simplicialJoin (Δ[1] : SSet.{0}) Δ[0] ⟶ sheets,
      first ≫ projection = baseCone ∧ second ≫ projection = baseCone ∧
        IsColimitDiagram first ∧ IsColimitDiagram second ∧ first ≠ second := by
  let hT : IsTerminal base := Functor.isTerminalConst _ Types.isTerminalPUnit
  have h (b : Fin 2) := exists_colimitDiagram_lift_of_leftFibrations projection
    projection_leftFibrations (isWeaklyContractible_stdSimplex ⦋1⦌) (sourceDiagram b) baseCone
    (hT.hom_ext _ _) baseCone_isColimit
  obtain ⟨first, h₀, hfirst, hfirstColim⟩ := h 0
  obtain ⟨second, h₁, hsecond, hsecondColim⟩ := h 1
  refine ⟨first, second, hfirst, hsecond, hfirstColim, hsecondColim, fun heq ↦ ?_⟩
  have hSource : sourceDiagram 0 = sourceDiagram 1 := h₀.symm.trans
    ((congrArg (simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫ ·) heq).trans h₁)
  have hVertex := congrArg (fun g ↦ SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ g)) hSource
  exact (by decide : (0 : Fin 2) ≠ 1) (by
    simpa only [sourceDiagram, SSet.comp_const, SSet.yonedaEquiv_const] using hVertex)
