module

import HigherToposTheory.Chapter2.CartesianFibrationEquivalence
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-! The walking isomorphism projects to a point as a nonmonic Cartesian fibration.
Its one-vertex inclusion is a categorical equivalence that fails the trivial-fibration test. -/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private theorem endpoints_ne : coherentIso.x₀.{0} ≠ coherentIso.x₁ := by
  intro h
  exact Bool.false_ne_true
    (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) h)

private abbrev projection : coherentIso.{0} ⟶ ⊤_ SSet.{0} := terminal.from _

example : IsCartesianFibration projection ∧ ¬ Mono projection ∧
    SimplicialMap.IsCategoricalEquivalence projection := by
  let : (⊤_ SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hRight : IsRightFibration projection := by
    apply (isRightFibration_iff_rightFibrations _).2
    rintro _ _ _ ⟨i, _⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  have hCartesian := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRight).1
  refine ⟨hCartesian, ?_, ?_⟩
  · intro hMono
    have h : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0}) =
        SSet.const coherentIso.x₁ := (cancel_mono projection).1 (terminal.hom_ext _ _)
    apply endpoints_ne
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  · apply (isCategoricalEquivalence_iff_trivialKanFibrations_of_isCartesianFibration _ hCartesian).2
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact coherentIso.rlp_terminal_from

example : SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{0} ∧
    ¬ trivialKanFibrations coherentIso.sourceInclusion.{0} := by
  refine ⟨SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    coherentIso.categoricalEquivalence_sourceInclusion, ?_⟩
  intro h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  let i := coherentIso.sourceInclusion.{0}
  let : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  have square : CommSq (𝟙 _) i i (𝟙 _) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  obtain ⟨lift⟩ := (h i inferInstance).sq_hasLift square |>.exists_lift
  let s : coherentIso.{0} ⟶ Δ[0] := lift.l
  have hs : s ≫ coherentIso.sourceInclusion = 𝟙 _ := lift.fac_right
  rw [coherentIso.sourceInclusion_eq_const, SSet.comp_const] at hs
  have hPoints := congrArg (fun k : coherentIso.{0} ⟶ coherentIso.{0} ↦
    (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0}) ≫ k) hs
  rw [SSet.comp_const, Category.comp_id] at hPoints
  apply endpoints_ne
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hPoints
