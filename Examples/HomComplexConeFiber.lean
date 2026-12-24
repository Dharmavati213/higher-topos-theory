module

import HigherToposTheory.Chapter4.HomComplexConeFiber
import Mathlib.Algebra.Category.Grp.Biproducts

/-! The sign in the Hom-complex cone/fiber isomorphism of Hub #4097: in degree `-1` the second
coordinate of `descCochain a b` is `-a`, not `a`, for cochain complexes of abelian groups. -/

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace HigherToposTheory.HomComplexConeFiber.Examples

theorem homConeIso_neg_one {U V W : CochainComplex AddCommGrpCat.{0} ℤ} (f : U ⟶ V)
    (a : Cochain U W (-1 - 1)) (b : Cochain V W (-1)) :
    (homConeIso (W := W) f).hom.f (-1) (mappingCone.descCochain f a b (by omega)) = (b, -a) := by
  rw [homConeIso_hom_f_descCochain]
  have : (-1 : ℤ).negOnePow = -1 := by decide
  rw [this, Units.neg_smul, one_smul]

/-- In degree `0` the sign is `+1`. -/
theorem homConeIso_zero {U V W : CochainComplex AddCommGrpCat.{0} ℤ} (f : U ⟶ V)
    (a : Cochain U W (0 - 1)) (b : Cochain V W 0) :
    (homConeIso (W := W) f).hom.f 0 (mappingCone.descCochain f a b (by omega)) = (b, a) := by
  rw [homConeIso_hom_f_descCochain, Int.negOnePow_zero, one_smul]

end HigherToposTheory.HomComplexConeFiber.Examples
