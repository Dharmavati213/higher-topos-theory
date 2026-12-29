module

import HigherToposTheory.Chapter6.UniversalColimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

section PublicApiCheck

#check @HigherToposTheory.edgeEndpointPoint
#check @HigherToposTheory.edgeEndpointPoint_zero
#check @HigherToposTheory.edgeEndpointPoint_one
#check @HigherToposTheory.isColimitDiagram_iff_of_areHomotopic
#check @HigherToposTheory.isColimitDiagram_comp_iff_of_areHomotopic
#check @HigherToposTheory.isColimitDiagram_of_isColimitDiagram_comp_fixedTargetSource
#check @HigherToposTheory.isColimitDiagram_iff_isColimitDiagram_comp_fixedTargetSource
#check @HigherToposTheory.arrowPullbackCorrespondence
#check @HigherToposTheory.slicePullbackCorrespondence
#check @HigherToposTheory.exists_arrowPullbackFunctor
#check @HigherToposTheory.exists_slicePullbackFunctor
#check @HigherToposTheory.HasUniversalColimitsOfShape
#check @HigherToposTheory.HasUniversalColimits
#check @HigherToposTheory.areHomotopic_slicePullback_arrowPullback
#check @HigherToposTheory.hasUniversalColimitsOfShape_iff_slicePullback
#check @HigherToposTheory.hasUniversalColimits_iff_slicePullback
#check @HigherToposTheory.arrowTranspose
#check @HigherToposTheory.arrowTranspose_involutive
#check @HigherToposTheory.isLimitDiagram_arrowCoherentSquare_transpose
#check @HigherToposTheory.fatConeApexEdge
#check @HigherToposTheory.fatConeEndpointSlice
#check @HigherToposTheory.fatConeEndpointSlice_source
#check @HigherToposTheory.rightConeJoinPointIso
#check @HigherToposTheory.simplicialJoinInl_rightConeJoinPointIso
#check @HigherToposTheory.simplicialJoinInr_rightConeJoinPointIso
#check @HigherToposTheory.joinIntervalOvercategoryDiagram
#check @HigherToposTheory.joinIntervalOvercategoryDiagram_projection
#check @HigherToposTheory.hasUniversalColimitsOfShape_iff_fatCone
#check @HigherToposTheory.universalColimitsOfShape_tfae
#check @HigherToposTheory.hasUniversalColimitsOfShape_iff_cartesianTransformation
#check @HigherToposTheory.hasUniversalColimits_tfae
#check @HigherToposTheory.hasUniversalColimits_iff_cartesianTransformation
#check @HigherToposTheory.isInitial_iff_isColimitDiagram_empty
#check @HigherToposTheory.isInitial_of_edge_to_isInitial
#check @HigherToposTheory.HasUniversalColimits.isInitial_of_edge_to_isInitial

end PublicApiCheck

section ExposeUnfoldingTests

example {K X : SSet.{0}} :
    HigherToposTheory.HasUniversalColimitsOfShape K X ↔
      HigherToposTheory.IsCartesianFibration (arrowEndpoint X 1) ∧
        ∀ (f : (Δ[1] : SSet.{0}) ⟶ X)
          (g : HigherToposTheory.fixedTargetArrowFiber (HigherToposTheory.edgeEndpointPoint f 1) ⟶
            HigherToposTheory.fixedTargetArrowFiber (HigherToposTheory.edgeEndpointPoint f 0)),
          (HigherToposTheory.arrowPullbackCorrespondence f).IsAssociatedRight g →
          ∀ q : HigherToposTheory.simplicialRightCone K ⟶
            HigherToposTheory.fixedTargetArrowFiber (HigherToposTheory.edgeEndpointPoint f 1),
            HigherToposTheory.IsColimitDiagram q →
            HigherToposTheory.IsColimitDiagram (q ≫ g) :=
  Iff.rfl

example {X : SSet.{0}} :
    HigherToposTheory.HasUniversalColimits X ↔
      ∀ K : SSet.{0}, HigherToposTheory.HasUniversalColimitsOfShape K X :=
  Iff.rfl

example {X : SSet.{0}} (f : (Δ[1] : SSet.{0}) ⟶ X) :
    HigherToposTheory.arrowPullbackCorrespondence f =
      HigherToposTheory.IntervalCorrespondence.ofEdge (arrowEndpoint X 1) f :=
  rfl

example {X : SSet.{0}} (F : (Δ[1] : SSet.{0}) ⟶ (ihom Δ[1]).obj X) :
    HigherToposTheory.arrowTranspose F =
      curry ((β_ (Δ[1] : SSet.{0}) Δ[1]).hom ≫ uncurry F) :=
  rfl

example {A X : SSet.{0}} (α : HigherToposTheory.fatJoin A (Δ[0] : SSet.{0}) ⟶ (ihom Δ[1]).obj X) :
    HigherToposTheory.fatConeApexEdge α =
      HigherToposTheory.arrowVertexEquiv X
        (SSet.yonedaEquiv (HigherToposTheory.fatJoinInr A (Δ[0] : SSet.{0}) ≫ α)) :=
  rfl

example (K : SSet.{0}) :
    HigherToposTheory.rightConeJoinPointIso K =
      LeanFormalizations.Quasicategories.simplicialJoinAssociator K (Δ[0] : SSet.{0}) Δ[0] ≪≫
        HigherToposTheory.simplicialJoinBifunctor.mapIso
          ((Iso.refl K).prod (HigherToposTheory.simplicialJoinStdIso 0 0)) :=
  rfl

end ExposeUnfoldingTests
