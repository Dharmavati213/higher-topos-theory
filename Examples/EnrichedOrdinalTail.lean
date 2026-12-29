import HigherToposTheory.Chapter1.EnrichedOrdinalTail

/-! Append the edge from vertex two to vertex three of the actual enriched
three-simplex, then omit the middle vertex of its original face. -/

open CategoryTheory EnrichedCategory MonoidalCategory SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace EnrichedOrdinalTailExamples

noncomputable section

private abbrev target : SmallSimplicialCategory.{u} := cosimplicialThickening.obj ⦋3⦌

private abbrev face : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ target :=
  cosimplicialThickening.map (enrichedOrdinalTailFace 2)

private abbrev endpoint : target.{u} := enrichedOrdinalLast 3

private def nextArrow : ForgetEnrichment.of SSet.{u} (face.obj (enrichedOrdinalLast 2)) ⟶
    ForgetEnrichment.of SSet.{u} endpoint :=
  (eHomEquiv SSet.{u}).symm (SimplicialThickening.pathVertex (Fin.le_last _))

-- The source and target of the last path lie at two distinct vertices of
-- the ordinal thickening, and the actual appended edge is the given path.
example :
    face.{u}.obj (enrichedOrdinalLast 2) ≠ endpoint.{u} ∧
    SimplicialThickening.pathVertex (enrichedOrdinalPenultimate_le_last.{u} 2) ≫
        (appendEnrichedOrdinalArrow face.{u} nextArrow).map (enrichedOrdinalPenultimate 2)
          (enrichedOrdinalLast 3) ≫
        eqToHom (by
          rw [appendEnrichedOrdinalArrow_obj_of_ne_last face.{u} nextArrow (by
                intro h
                have hv := congrArg (fun i : SimplicialThickening (ULift.{u} (Fin 4)) ↦
                  i.as.down.val) h
                change 2 = 3 at hv
                omega),
              enrichedOrdinalTailCollapse_obj_penultimate, appendEnrichedOrdinalArrow_last face nextArrow]
          rfl) =
      SimplicialThickening.pathVertex
        (i := face.{u}.obj (enrichedOrdinalLast 2)) (j := endpoint.{u}) (Fin.le_last _) := by
  constructor
  · intro h
    have hv := congrArg (fun i : SimplicialThickening (ULift.{u} (Fin 4)) ↦ i.as.down.val) h
    change 2 = 3 at hv
    omega
  · exact Eq.trans (appendEnrichedOrdinalArrow_last_edge face nextArrow)
      ((eHomEquiv SSet.{u}).apply_symm_apply _)

-- Omit the old middle vertex. In the enlarged ordinal this retains
-- vertices zero, two and three, so it preserves the designated last arrow.
example :
    cosimplicialThickening.{u}.map (enrichedOrdinalTailMap (SimplexCategory.δ (1 : Fin 3))) ≫
        appendEnrichedOrdinalArrow face nextArrow =
      appendEnrichedOrdinalArrow (cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 3)) ≫ face)
        (eqToHom (congrArg (fun i ↦ ForgetEnrichment.of SSet.{u} (face.obj i))
          (enrichedOrdinalMap_obj_last _ (by decide))) ≫ nextArrow) :=
  appendEnrichedOrdinalArrow_naturality (SimplexCategory.δ (1 : Fin 3)) (by decide) face nextArrow

end

end EnrichedOrdinalTailExamples
