module

import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-! The source inclusion into the walking isomorphism and its retraction are right exact
at `ℵ₀` in a cardinal universe independent of the simplicial sets. -/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial

private noncomputable abbrev collapse : coherentIso.{0} ⟶ (Δ[0] : SSet.{0}) :=
  stdSimplex.isTerminalObj₀.from _

example : IsKappaRightExact coherentIso.sourceInclusion.{0} Cardinal.aleph0.{1} ∧
    IsKappaRightExact collapse Cardinal.aleph0.{1} ∧ ¬ IsIso coherentIso.sourceInclusion.{0} := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  have hF : SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{0} :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      coherentIso.categoricalEquivalence_sourceInclusion
  have hκ : Cardinal.aleph0.{1}.IsRegular := Cardinal.isRegular_aleph0
  have hComp : coherentIso.sourceInclusion.{0} ≫ collapse = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨isKappaRightExact_of_isCategoricalEquivalence hκ hF,
    (isKappaRightExact_comp_iff_of_isCategoricalEquivalence hF collapse).1 ?_, ?_⟩
  · rw [hComp]
    exact isKappaRightExact_of_isIso hκ (𝟙 _)
  · intro hIso
    let := hIso
    have hSurj := (isIso_iff_bijective
      (coherentIso.sourceInclusion.{0}.app (op ⦋0⦌))).1 inferInstance
    obtain ⟨v, hv⟩ := hSurj.surjective coherentIso.x₁
    rw [coherentIso.sourceInclusion_eq_const] at hv
    exact coherentIso_x₀_ne_x₁ hv
