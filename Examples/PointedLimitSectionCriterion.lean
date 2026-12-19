module

import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Idempotents

open CategoryTheory SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev TwoPoints := KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)

private abbrev interval := (Δ[1] : SSet.{1})

private def twoPointCone : simplicialLeftCone interval ⟶ spaces.{0} :=
  SSet.const (spaces.ofKan TwoPoints)

-- Over the interval the constant cone at a discrete two-point space is
-- limiting. Its pointed section restriction is the actual homotopy equivalence.
example : HasSimplicialHomotopyInverse
    (sectionSpaceRestriction (simplicialLeftConeDiagram.app interval) pointedSpacesProjection twoPointCone) := by
  apply (isLimitDiagram_iff_pointedSectionRestriction twoPointCone).1
  apply (isLimitDiagram_iff_isColimitDiagram_opposite twoPointCone).2
  let : spaces.{0}.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hk : HigherToposTheory.IsWeaklyContractible interval.op :=
    (isWeaklyContractible_op_iff interval).2 (isWeaklyContractible_stdSimplex ⦋1⦌)
  have h : oppositeLimitConeDiagram twoPointCone = SSet.const (opObjEquiv.symm (spaces.ofKan TwoPoints)) := by
    rfl
  rw [h]
  exact isColimitDiagram_const_of_isWeaklyContractible hk _
