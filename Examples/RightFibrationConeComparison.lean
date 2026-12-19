module

import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter4.RightFibrationConeComparison

/-!
The two sections of the walking-arrow projection selected by the vertices
of the walking isomorphism become distinct sections in the slice after
pullback along the map from the walking arrow.
-/

open CategoryTheory Limits SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.RightFibrationConeComparison

noncomputable section

private abbrev B : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso

private abbrev projection : B ⨯ J ⟶ B := Limits.prod.fst

private theorem projectionRightFibration : rightFibrations projection := by
  have hJ : rightFibrations (terminal.from J) := by
    rintro _ _ _ ⟨_, _⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  exact rightFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' B J).flip hJ

private def sectionAt (x : J _⦋0⦌) : B ⟶ B ⨯ J :=
  prod.lift (𝟙 _) (SSet.const x)

example :
    ∃ (D : SSet.{0}) (b : B ⟶ D) (v : (Δ[0] : SSet.{0}) ⟶ D)
      (a : B ⨯ J ⟶ leftJoinExtensions v),
      D.Quasicategory ∧ IsPullback a projection (leftJoinExtensionsProjection v) b ∧
        sectionAt coherentIso.x₀ ≫ a ≠ sectionAt coherentIso.x₁ ≫ a := by
  obtain ⟨D, b, v, a, hD, h⟩ :=
    exists_rightFibration_pullback_slice projection projectionRightFibration
  refine ⟨D, b, v, a, hD, h, ?_⟩
  intro he
  have hs : sectionAt coherentIso.x₀ = sectionAt coherentIso.x₁ :=
    h.hom_ext he (by simp [sectionAt])
  have hv := congrArg
    (fun s : B ⟶ B ⨯ J ↦ SSet.yonedaEquiv (stdSimplex.δ 1 ≫ s ≫ prod.snd)) hs
  exact coherentIso_x₀_ne_x₁
    (by simpa only [sectionAt, prod.lift_snd, SSet.comp_const, SSet.yonedaEquiv_const] using hv)

end

end HigherToposTheory.Examples.RightFibrationConeComparison
