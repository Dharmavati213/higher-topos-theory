module

import HigherToposTheory.Chapter5.FilteredCategoricalEquivalences
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial

namespace FilteredCategoricalEquivalencesExamples

private abbrev point : SSet.{0} := Δ[0]

private theorem source_equivalence : SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{0} :=
  .of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion

private theorem source_not_iso : ¬ IsIso coherentIso.sourceInclusion.{0} := by
  intro hIso
  let := hIso
  have hSurj := (isIso_iff_bijective (coherentIso.sourceInclusion.{0}.app (op ⦋0⦌))).1 inferInstance
  obtain ⟨v, hv⟩ := hSurj.surjective coherentIso.x₁
  rw [coherentIso.sourceInclusion_eq_const] at hv
  exact coherentIso_x₀_ne_x₁ hv

-- The point-to-walking-isomorphism map transports filteredness and the actual
-- undercategory. Its reversed zigzag comparison lets the identity diagram
-- of the walking isomorphism extend from a κ-small model.
example {κ : Cardinal.{1}} (hκ : κ.IsRegular) :
    ¬ IsIso coherentIso.sourceInclusion.{0} ∧
    SimplicialMap.IsCategoricalEquivalence (simplicialUndercategoryPostcomp (𝟙 point)
      coherentIso.sourceInclusion.{0}) ∧ IsKappaFiltered coherentIso.{0} κ ∧
      ∃ c : simplicialRightCone coherentIso.{0} ⟶ coherentIso.{0},
        simplicialRightConeDiagram.app coherentIso.{0} ≫ c = 𝟙 coherentIso.{0} := by
  let : point.KanComplex := kanComplex_standardPoint
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  have hPoint : IsKappaFiltered point κ :=
    isKappaFiltered_of_retraction hκ (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hIso := (isKappaFiltered_iff_of_isCategoricalEquivalence source_equivalence).1 hPoint
  have hSmall : HasCardinalLT point.N κ :=
    ((hasCardinalLT_aleph0_iff point.N).2 inferInstance).of_le hκ.aleph0_le
  have hShape : Relation.EqvGen
      (fun A B : SSet.{0} ↦ ∃ f : A ⟶ B, SimplicialMap.IsCategoricalEquivalence f) coherentIso point :=
    .symm _ _ (.rel _ _ ⟨coherentIso.sourceInclusion, source_equivalence⟩)
  exact ⟨source_not_iso, source_equivalence.simplicialUndercategoryPostcomp (𝟙 point), hIso,
    hIso.extend_of_categoricallySmall hSmall hShape (𝟙 coherentIso.{0})⟩

end FilteredCategoricalEquivalencesExamples
