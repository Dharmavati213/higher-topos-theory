module

import HigherToposTheory.Chapter2.ContravariantRightFibrationInclusion
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

/-! The two original sheets over the walking edge remain distinct after
bifibrant replacement. Each sheet still moves across the whole base. -/

open CategoryTheory Limits MonoidalCategory SSet
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.ContravariantRightFibrationInclusion

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev D : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def twoSheets : RightFibrationSlice I :=
  ⟨Over.mk (fst I D),
    rightFibrations.of_isPullback (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct I D) terminalIsTerminal).flip
      ((rightFibrations_terminal_iff_kanComplex D).2 (kanComplex_const Bool))⟩

private def sheet (b : Bool) : I ⟶ I ⊗ D := lift (𝟙 _) (SSet.const b)

private theorem sheet_ne : sheet false ≠ sheet true := by
  intro h
  have e := congrArg (fun q : I ⟶ I ⊗ D ↦ q ≫ snd I D) h
  simp only [sheet, CartesianMonoidalCategory.lift_snd] at e
  have hval := ConcreteCategory.congr_hom (congrArg (fun a : I ⟶ D ↦ a.app (Opposite.op ⦋0⦌)) e)
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact Bool.noConfusion hval

example :
    SimplicialFunctor.IsGeometricEquivalence (contravariantBifibrantToRightFibration I) ∧
      ∃ (B : ContravariantBifibrantSlice I) (f : twoSheets.obj ⟶ B.obj),
        HasSimplicialHomotopyInverseOver f ∧
          (∀ b : Bool, sheet b ≫ f.left ≫ B.obj.hom = 𝟙 I) ∧
            sheet false ≫ f.left ≠ sheet true ≫ f.left := by
  obtain ⟨B, f, hc, _, hf⟩ := exists_contravariantBifibrantReplacement twoSheets
  refine ⟨contravariantBifibrantToRightFibration_simplex 1, B, f, hf, ?_, ?_⟩
  · intro b
    calc
      _ = sheet b ≫ twoSheets.obj.hom := congrArg (sheet b ≫ ·) (Over.w f)
      _ = _ := CartesianMonoidalCategory.lift_fst _ _
  · let : Mono f.left := (contravariantCofibrations_iff f).1 hc
    exact fun h ↦ sheet_ne ((cancel_mono f.left).1 h)

end

end HigherToposTheory.Examples.ContravariantRightFibrationInclusion
