module

import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.CartesianIntervalCorrespondence
open scoped Simplicial

namespace HigherToposTheory.CartesianIntervalCorrespondence.Examples

noncomputable section

private abbrev Source := (Δ[2] : SSet.{2})
private abbrev Target := (Δ[1] : SSet.{2})
private abbrev lastSide : Target ⟶ Source := stdSimplex.δ (0 : Fin 3)
private abbrev lastVertex : Target _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

-- The chosen cross edge for the last side of a triangle remembers its
-- actual image vertex and ends at the specified target-fiber vertex.
example :
    let edge := crossEdgeOver lastSide lastVertex
    IsCartesianEdge (totalOver lastSide).hom edge.left ∧
      (probeEquiv lastSide _ edge).base = SSet.const (stdSimplex.obj₀Equiv.symm 2) ∧
      edge.left ≫ (totalOver lastSide).hom = 𝟙 Target ∧
      stdSimplex.δ (0 : Fin 2) ≫ edge.left =
        SSet.const lastVertex ≫ (targetFiberIso lastSide).hom ≫ pullback.fst _ _ := by
  refine ⟨crossEdgeOver_isCartesian _ _, ?_, Over.w _, crossEdgeOver_atTarget _ _⟩
  rw [crossEdgeOver_base]
  congr 1

-- Compare any correspondence for the final side with the explicit dependent-product model.
example (M : IntervalCorrespondence Source Target) (hM : IsCartesianFibration M.projection)
    (h : M.IsAssociatedRight lastSide) :
    ∃ (Q : IntervalCorrespondence Source Target) (toM : Q.total ⟶ M.total)
      (toModel : Q.total ⟶ (correspondence lastSide).total),
      IsCartesianFibration Q.projection ∧ Q.IsAssociatedRight lastSide ∧
      categoricalEquivalences toM ∧ categoricalEquivalences toModel ∧
      toM ≫ M.projection = Q.projection ∧ toModel ≫ (correspondence lastSide).projection = Q.projection ∧
      Q.sourceInclusion ≫ toM = M.sourceInclusion ∧
      Q.sourceInclusion ≫ toModel = (correspondence lastSide).sourceInclusion ∧
      Q.targetInclusion ≫ toM = M.targetInclusion ∧
      Q.targetInclusion ≫ toModel = (correspondence lastSide).targetInclusion :=
  exists_commonCartesianIntervalCorrespondence M (correspondence lastSide) lastSide hM
    (isCartesianFibration_correspondence lastSide) h (isAssociatedRight lastSide)

end

end HigherToposTheory.CartesianIntervalCorrespondence.Examples
