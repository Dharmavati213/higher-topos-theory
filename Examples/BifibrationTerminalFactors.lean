module

import HigherToposTheory.Chapter2.BifibrationTerminalFactors
import HigherToposTheory.Chapter2.InitialFinalObjects
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Terminal-factor bifibrations over a base that is not a quasicategory

The projection from the product with the walking isomorphism has a
nontrivial Kan fiber. The middle horn used as the nonterminal factor
has a missing inner horn, so the restricted quasicategory-base theorem
does not apply.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace BifibrationTerminalFactorsExamples

noncomputable section

private abbrev H : SSet.{0} := Λ[2, 1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := coherentIso

private theorem projection_hasLiftingProperty {A D B : SSet.{0}} (i : A ⟶ D) [Mono i] :
    HasLiftingProperty i (snd I B) := by
  constructor
  intro a f sq
  have sqI : CommSq (a ≫ fst I B) i (terminal.from I) (terminal.from D) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨L⟩ := (coherentIso.rlp_terminal_from i (monomorphisms.infer_property i)).sq_hasLift
    sqI |>.exists_lift
  refine CommSq.HasLift.mk' ⟨CartesianMonoidalCategory.lift L.l f, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, L.fac_left]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, sq.w]
  · exact CartesianMonoidalCategory.lift_snd _ _

private theorem leftProjection (B : SSet.{0}) : IsLeftFibration (snd I B) := by
  intro n k _
  exact projection_hasLiftingProperty (horn (n + 1) k).ι

private theorem rightProjection (B : SSet.{0}) : IsRightFibration (snd I B) := by
  intro n k _
  exact projection_hasLiftingProperty (horn (n + 1) k).ι

example : ¬ H.Quasicategory ∧
    IsBifibration (snd I (H ⊗ P)) ∧ IsBifibration (snd I (P ⊗ H)) :=
  ⟨not_quasicategory_horn_two_one,
    (isBifibration_iff_isLeftFibration_of_isTerminal stdSimplex.isTerminalObj₀).2
      (leftProjection (H ⊗ P)),
    (isBifibration_iff_isRightFibration_of_isTerminal stdSimplex.isTerminalObj₀).2
      (rightProjection (P ⊗ H))⟩

/-- The base simplex repeats the target of the first edge of the middle horn. -/
private def bottom : (Δ[2] : SSet.{0}) ⟶ H ⊗ P :=
  CartesianMonoidalCategory.lift
    (stdSimplex.σ (1 : Fin 2) ≫ horn.ι (1 : Fin 3) 2 (by decide))
    (stdSimplex.isTerminalObj₀.from _)

private theorem bottom_finalDegenerate : IsDegenerateEdge (stdSimplexFinalEdge 1 ≫ bottom) := by
  apply isDegenerateEdge_of_fst stdSimplex.isTerminalObj₀
  have he : stdSimplexFinalEdge.{0} 1 ≫ stdSimplex.σ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  change IsDegenerateEdge ((stdSimplexFinalEdge 1 ≫ bottom) ≫ fst H P)
  rw [Category.assoc, bottom, CartesianMonoidalCategory.lift_fst, ← Category.assoc, he, SSet.const_comp]
  exact ⟨_, rfl⟩

private def top : (Λ[2, 2] : SSet.{0}) ⟶ I ⊗ (H ⊗ P) :=
  CartesianMonoidalCategory.lift
    ((horn 2 (2 : Fin 3)).ι ≫ SSet.yonedaEquiv.symm coherentIso.invHomId.simplex)
    ((horn 2 (2 : Fin 3)).ι ≫ bottom)

private theorem square : CommSq top (horn 2 (2 : Fin 3)).ι (snd I (H ⊗ P)) bottom :=
  ⟨by exact CartesianMonoidalCategory.lift_snd _ _⟩

/-- The lifted final edge is the walking isomorphism, although its base edge
is constant and the base has a missing inner horn. -/
example : ∃ l : (Δ[2] : SSet.{0}) ⟶ I ⊗ (H ⊗ P),
    l ≫ snd I (H ⊗ P) = bottom ∧
    SSet.yonedaEquiv (stdSimplexFinalEdge 1 ≫ l ≫ fst I (H ⊗ P)) =
      coherentIso.hom.edge := by
  obtain ⟨L⟩ := (hasLift_lastHorn_of_isLeftFibration_of_degenerateFinalEdge
    (leftProjection (H ⊗ P)) square bottom_finalDegenerate).exists_lift
  refine ⟨L.l, L.fac_right, ?_⟩
  have he : stdSimplexFinalEdge.{0} 1 = (horn.ι (2 : Fin 3) 0 (by decide)) ≫
      (horn 2 (2 : Fin 3)).ι := by
    rw [horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases j <;> rfl
  have hL : (horn 2 (2 : Fin 3)).ι ≫ L.l = top := L.fac_left
  rw [he, Category.assoc, reassoc_of% hL, top, CartesianMonoidalCategory.lift_fst]
  rw [horn.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    coherentIso.invHomId.d₀]

end

end BifibrationTerminalFactorsExamples
