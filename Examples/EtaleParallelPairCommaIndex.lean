module

import HigherToposTheory.Chapter6.EtaleParallelPairCommaIndex

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.AugmentedParallelPair

private abbrev cut011 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1
private abbrev cut001 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0

-- The two moving cuts are exactly the two degree-one summands of the cofinal family.
example :
    (commaFamily.{0} 2).obj ⟨⟨some 0⟩⟩ = commaOne cut011 ∧
    (commaFamily.{0} 2).obj ⟨⟨some 1⟩⟩ = commaOne cut001 := by
  exact ⟨congrArg commaOne (show cut 0 = cut011 by decide),
    congrArg commaOne (show cut 1 = cut001 by decide)⟩

-- The outer faces preserve one cut and collapse the other to different endpoints.
example :
    (commaTransition.{0} (SimplexCategory.δ 2)).obj (commaOne cut011) =
      commaOne (𝟙 ⦋1⦌) := by
  rw [commaTransition_one]
  exact congrArg commaOne (show SimplexCategory.δ 2 ≫ cut011 = 𝟙 _ by decide)

example :
    (commaTransition.{0} (SimplexCategory.δ 2)).obj (commaOne cut001) ⟶ commaZero 1 :=
  commaTransition_collapse _ _ 0 (by decide)

example :
    (commaTransition.{0} (SimplexCategory.δ 0)).obj (commaOne cut001) =
      commaOne (𝟙 ⦋1⦌) := by
  rw [commaTransition_one]
  exact congrArg commaOne (show SimplexCategory.δ 0 ≫ cut001 = 𝟙 _ by decide)

example :
    (commaTransition.{0} (SimplexCategory.δ 0)).obj (commaOne cut011) ⟶ commaZero 1 :=
  commaTransition_collapse _ _ 1 (by decide)

example :
    (commaTransition_collapse.{0} (SimplexCategory.δ 2) cut001 0 (by decide)).left ≠
      (commaTransition_collapse.{0} (SimplexCategory.δ 0) cut011 1 (by decide)).left := by
  simp only [commaTransition_collapse_left]
  intro h
  have h' := congrArg (fun f : one.{0} ⟶ zero.{0} =>
    (WithInitial.down f.hom.unop.down.val).toOrderHom 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) h'

-- The inner face preserves both cuts, and the degeneracy sends the identity to 001.
example :
    (commaTransition.{0} (SimplexCategory.δ 1)).obj (commaOne cut011) =
      commaOne (𝟙 ⦋1⦌) ∧
    (commaTransition.{0} (SimplexCategory.δ 1)).obj (commaOne cut001) =
      commaOne (𝟙 ⦋1⦌) := by
  constructor <;> rw [commaTransition_one] <;> congr 1 <;> decide

example :
    (commaTransition.{0} (SimplexCategory.σ 0)).obj (commaOne (𝟙 ⦋1⦌)) =
      commaOne cut001 := by
  rw [commaTransition_one, Category.comp_id]

end HigherToposTheory.AugmentedParallelPair
