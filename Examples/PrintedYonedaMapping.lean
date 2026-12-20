module

import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter5.PrintedYonedaSections

/-!
Evaluate the actual curried Yoneda map on the walking arrow. The source
edge has distinct endpoints, and the enriched map supplied by that very
edge is recovered by evaluation at the original identity.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace PrintedYonedaMappingExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]

private abbrev edge : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)

private abbrev src : I _⦋0⦌ := I.δ 1 edge

private abbrev tgt : I _⦋0⦌ := I.δ 0 edge

private abbrev E := SSet.uliftFunctor.{1, 0}.obj I

private theorem endpoints_distinct : src ≠ tgt := by
  intro h
  have h' := congrArg (SSet.stdSimplex.obj₀Equiv (n := 1)) h
  exact (by decide : (0 : Fin 2) ≠ 1) h'

private abbrev liftedSrc : E _⦋0⦌ := ULift.up src

private abbrev liftedTgt : E _⦋0⦌ := ULift.up tgt

private def liftedEdge : Edge liftedSrc liftedTgt :=
  Edge.mk (ULift.up edge) rfl rfl

private def sharedArrowMap :
    (Δ[0] : SSet.{1}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace liftedSrc liftedTgt :=
  SSet.yonedaEquiv.symm ((rightMappingSpaceVertexEquiv liftedSrc liftedTgt).symm liftedEdge)

private def arrowMap :
    (Δ[0] : SSet.{1}) ⟶ HigherToposTheory.rightMappingSpace liftedSrc liftedTgt :=
  sharedArrowMap ≫ (rightMappingSpaceIso liftedSrc liftedTgt).inv

set_option backward.isDefEq.respectTransparency false in
private def unitEdge : CoherentNerveEdge (printedYonedaObject src) (printedYonedaObject tgt) :=
  ⟨topologicalCoherentRealizationAdjunction.unit.app I, by
    constructor
    · rw [SSet.yonedaEquiv_comp]
      exact printedYonedaObject_unit src
    · rw [SSet.yonedaEquiv_comp]
      exact printedYonedaObject_unit tgt⟩

private def enrichedArrow :
    (printedYonedaObject src ⟶[SSet.{0}] printedYonedaObject tgt) _⦋0⦌ :=
  coherentNerveEdgeEquiv _ _ unitEdge

set_option backward.isDefEq.respectTransparency false in
example : liftedSrc ≠ liftedTgt ∧
    (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[0] : SSet.{1}) _ _
      (arrowMap ≫ HigherToposTheory.rightMappingSpaceMap (printedYonedaEmbedding I) liftedSrc liftedTgt)).val ≫
        evalAtVertex (printedYonedaEvaluationVertex src) spaces.{0} =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{1} 0 0).hom ≫ SSet.yonedaEquiv.symm
        ((SSet.uliftFunctor.{1, 0}.map (topologicalCoherentRealizationAdjunction.unit.app I) ≫
          liftedSimplicialNerveMap (printedYonedaEvaluationLabel src)).app (op ⦋1⦌) (ULift.up edge)) ∧
    (evalAtVertex (printedYonedaIdentity src) (printedYonedaObject src ⟶[SSet.{0}] printedYonedaObject tgt)).app
      (op ⦋0⦌) ((printedYonedaEvaluationOnHom src (printedYonedaObject tgt)).app (op ⦋0⦌) enrichedArrow) =
      enrichedArrow := by
  refine ⟨fun e ↦ endpoints_distinct (congrArg ULift.down e), ?_, ?_⟩
  · rw [printedYonedaRightMappingFamily_evaluation, ← rightMappingSpaceIso_probe,
      arrowMap, Category.assoc sharedArrowMap, Iso.inv_hom_id, Category.comp_id,
      sharedArrowMap, rightMappingSpaceHomEquiv_vertex_val, Equiv.apply_symm_apply, Category.assoc,
      SSet.yonedaEquiv_symm_comp]
    rfl
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (printedYonedaEvaluationLabel_identity src (printedYonedaObject tgt)) (op ⦋0⦌))
      enrichedArrow

private def mappedArrow :
    (Δ[0] : SSet.{1}) ⟶ HigherToposTheory.rightMappingSpace (printedYonedaVertex src) (printedYonedaVertex tgt) :=
  arrowMap ≫ HigherToposTheory.rightMappingSpaceMap (printedYonedaEmbedding I) liftedSrc liftedTgt

set_option backward.isDefEq.respectTransparency false in
-- The actual transformation from the walking arrow evaluates on the
-- literal source identity, in the strict slice of the original base.
example : liftedSrc ≠ liftedTgt ∧
    mappedArrow ≫ printedYonedaRightMappingToSections src tgt ≫
        pointSectionEvaluation pointedSpacesProjection (printedYonedaStrictProjection src ≫ printedYonedaPresheaf tgt)
          (printedYonedaStrictIdentity src) ≫
        eqToHom (congrArg (fun v : Δ[0] ⟶ spaces.{0} ↦ pullback pointedSpacesProjection v)
          (printedYonedaStrictIdentity_target src tgt)) ≫
        pullback.fst pointedSpacesProjection
          (SSet.const ((printedYonedaPresheaf tgt).app (op ⦋0⦌) (printedYonedaEvaluationVertex src))) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[0]) ≫
        ((printedYonedaStrictIdentity src ≫ printedYonedaStrictToPullback src) ▷ Δ[0]) ≫
        uncurry (SSet.ι₁ ≫ (mappedArrow ▷ Δ[1]) ≫ printedYonedaRightMappingPrismLift src tgt) := by
  refine ⟨fun e ↦ endpoints_distinct (congrArg ULift.down e), ?_⟩
  rw [pullback_fst_after_point_cast _ (printedYonedaStrictIdentity_target src tgt)]
  exact printedYonedaRightMappingToSections_atIdentity src tgt mappedArrow

end

end PrintedYonedaMappingExamples
