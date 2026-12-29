module

import HigherToposTheory.Chapter4.SmoothFilteredColimits
import HigherToposTheory.Chapter4.SmoothMaps
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

/-! A filtered diagram of projections over the walking edge folds one of three
discrete sheets onto another and keeps two sheets at its colimit. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HigherToposTheory SSet
open scoped Simplicial

namespace SmoothFilteredColimitsExamples

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev base : SSet.{0} := Δ[1]
private abbrev three : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Option Bool)
private abbrev two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def fold : three ⟶ two := (SimplicialObject.const (Type 0)).map (↾fun x ↦ x.getD false)

private def step : Over.mk (fst base three) ⟶ Over.mk (fst base two) :=
  Over.homMk (lift (fst base three) (snd base three ≫ fold)) (by simp)

private def stages : Fin 2 ⥤ Over base := ComposableArrows.mk₁ step

private def foldedCocone : Cocone stages := coconeOfDiagramTerminal (Fin.isTerminalLast 1) stages

private abbrev endpoint : point ⟶ base := stdSimplex.δ 0

/-- The stage map identifies the extra sheet and the original `false` sheet. -/
example : ¬ Mono (stages.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).left := by
  change ¬ Mono step.left
  intro h
  let a : point ⟶ base ⊗ three := lift endpoint (SSet.const none)
  let b : point ⟶ base ⊗ three := lift endpoint (SSet.const (some false))
  have eq : a ≫ step.left = b ≫ step.left := by
    change a ≫ lift (fst base three) (snd base three ≫ fold) =
      b ≫ lift (fst base three) (snd base three ≫ fold)
    apply CartesianMonoidalCategory.hom_ext
    · simp [a, b]
    · simp only [Category.assoc, lift_snd, lift_snd_assoc, a, b, SSet.const_comp]
      rfl
  have distinct := congrArg (fun k : point ⟶ base ⊗ three ↦ k ≫ snd base three)
    ((cancel_mono step.left).1 eq)
  have hlabels : (SSet.const (none : Option Bool) : point ⟶ three) =
      SSet.const (some false) := by simpa [a, b] using distinct
  have impossible : (none : Option Bool) = some false := SSet.yonedaEquiv.symm.injective
    ((SSet.yonedaEquiv_symm_zero _).trans (hlabels.trans (SSet.yonedaEquiv_symm_zero _).symm))
  cases impossible

private theorem foldedSmooth : IsSmooth foldedCocone.pt.hom := by
  apply isSmooth_of_isColimit_of_filtered (colimitOfDiagramTerminal (Fin.isTerminalLast 1) stages)
  intro j
  fin_cases j
  · exact isSmooth_fst base three
  · exact isSmooth_fst base two

/-- The actual colimit projection preserves the terminal-endpoint inclusion
and its strict fiber over that endpoint retains two distinct sheets. -/
example :
    IsRightAnodyne (((Over.pullback foldedCocone.pt.hom).map
      (Over.homMk endpoint (Category.comp_id endpoint) : Over.mk endpoint ⟶ Over.mk (𝟙 base))).left) ∧
    ∃ a b : point ⟶ pullback foldedCocone.pt.hom endpoint, a ≠ b := by
  constructor
  · exact foldedSmooth _ ((isCofinal_iff_isRightAnodyne_of_mono endpoint).1 isCofinal_terminalEndpoint)
  · change ∃ a b : point ⟶ pullback (fst base two) endpoint, a ≠ b
    let vertex (label : Bool) : point ⟶ pullback (fst base two) endpoint :=
      pullback.lift (lift endpoint (SSet.const label)) (𝟙 _) (by simp)
    refine ⟨vertex false, vertex true, fun eq ↦ ?_⟩
    have h := congrArg (fun k : point ⟶ pullback (fst base two) endpoint ↦
      k ≫ pullback.fst _ _ ≫ snd base two) eq
    have hlabels : (SSet.const false : point ⟶ two) = SSet.const true := by
      simpa [vertex] using h
    exact Bool.false_ne_true (SSet.yonedaEquiv.symm.injective
      ((SSet.yonedaEquiv_symm_zero _).trans
        (hlabels.trans (SSet.yonedaEquiv_symm_zero _).symm)))

end

end SmoothFilteredColimitsExamples
