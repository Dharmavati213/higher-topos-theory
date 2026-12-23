module

import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation


open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev L := SSet.uliftFunctor.{u+1,u}

set_option backward.isDefEq.respectTransparency false in
/-- The actual covariant Yoneda restriction at an original vertex preserves
each limiting cone in the lifted original quasicategory. -/
theorem printedCovariantYonedaRestriction_preservesLimits
    {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)
    {K : SSet.{u+1}} (q : simplicialLeftCone K ⟶ L.obj C)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ printedCovariantYonedaRestriction x) := by
  rw [printedCovariantYonedaRestriction_eq]
  let B := realizationSingularCategory C.op
  let a := realizationSingularCovariantObject x
  let i := realizationSingularCovariantPresentation C
  let h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex :=
    fun b ↦ realizationSingularCategory_kan C.op b a
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  change IsLimitDiagram (q ≫ coherentCovariantYonedaDiagram i a h)
  rw [covariantYoneda_precomp]
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : (Δ[0] : SSet.{u+1}) ⟶ D)
  have hD : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{u+1}] c).KanComplex :=
    fun b c ↦ (kanComplex_ulift_iff _).2 (realizationSingularCategory_kan C.op b.down c.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u+1} (coherentYonedaLift B))
      _ _ hD
  let : D.Quasicategory := quasicategory_op
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have hi : IsLimitDiagram (q ≫ i) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (realizationSingularCovariantPresentation_isCategoricalEquivalence C) q).2 hq
  have ht := (isLimitDiagram_iff_representableSectionRestriction (q ≫ i)).1 hi
    (coherentCovariantYonedaVertex a)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hpb := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection (coherentCovariantYonedaDiagram (q ≫ i) a h))
    leftFibrations_pointedSpacesProjection
  have e := coherentCovariantYonedaDiagramIso (q ≫ i) a h
  exact (isLimitDiagram_iff_classifiedSectionRestriction _ _ (LeftFibrationCovariantZigzag.of_iso e hpb)).2
    ((sectionRestriction_iff_baseChange hp (q ≫ i) (simplicialLeftConeDiagram.app K)).1 ht)

end
end HigherToposTheory.PresentableRepresentability
