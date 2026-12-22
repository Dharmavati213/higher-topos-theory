module

import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter2.OppositeColimitDiagrams

open CategoryTheory Opposite SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CartesianClassifierLimitSections

noncomputable section

/-- The constant cone at a small quasicategory over the interval. -/
abbrev constCone (C : SmallQuasicategory.{0}) :
    simplicialRightCone (Δ[1] : SSet.{1}) ⟶ catInfinity.{0}.op :=
  SSet.const (opObjEquiv.symm (catInfinity.vertexEquiv.symm C))

-- HTT Corollary 3.3.3.2 for the constant interval diagram with its literal classified
-- fibration: the limit is equivalent to the Cartesian sections over the interval.
example (C : SmallQuasicategory.{0}) :
    ∃ f : catInfinity.lift C ⟶ (MarkedSSet.flatMapOver
        (MarkedSSet.sharpDiagram (𝟙 (Δ[1] : SSet.{1})))
        (cartesianClassifierPullback (simplicialRightConeDiagram.app _ ≫ constCone C)) : SSet.{1}),
      categoricalEquivalences f := by
  let : catInfinity.{0}.op.Quasicategory := quasicategory_op
  have h := exists_categoricalEquivalence_limit_cartesianSections _ _
    (cartesianClassifierPullback_rlp _)
    (cartesianFibrationClassifiedBy_cartesianClassifierPullback
      (simplicialRightConeDiagram.app _ ≫ constCone C)) (constCone C) rfl
    ((isColimitDiagram_iff_isLimitDiagram_opposite _).1
      (isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex _) _))
  have hx : (constCone C).app (op ⦋0⦌) (simplicialRightConeVertex _) =
      opObjEquiv.symm (catInfinity.vertexEquiv.symm C) := by
    have h0 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
    simp only [constCone, SSet.const_app, h0]
    simp
  have hC := congrArg (fun x ↦ catInfinity.lift (catInfinity.vertexEquiv (opObjEquiv x))) hx
  simp only [Equiv.apply_symm_apply] at hC
  obtain ⟨f, hf⟩ := h
  exact ⟨eqToHom hC.symm ≫ f,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf⟩

end

end HigherToposTheory.Examples.CartesianClassifierLimitSections
