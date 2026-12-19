module

import HigherToposTheory.Chapter6.SemiSimplexCofinality

open CategoryTheory Opposite
open HigherToposTheory SemiSimplexCategory
open scoped Simplicial

namespace HigherToposTheory.Examples.SemiSimplexCofinality

/-- The word `(1, 2, 2)` over `[2]`. -/
private def word : ⦋2⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)

/-- The last two letters of `(1, 2, 2)` give the noninjective word `(2, 2)`. -/
private def repeated : SemiSimplexOver ⦋2⦌ :=
  CostructuredArrow.mk (Y := ⦋1⦌ₛ) (SimplexCategory.const ⦋1⦌ ⦋2⦌ 2)

private def longer : SemiSimplexOver ⦋2⦌ :=
  CostructuredArrow.mk (Y := ⦋2⦌ₛ) word

private def tailInclusion : repeated ⟶ longer :=
  CostructuredArrow.homMk (SemiSimplexCategory.homEquiv.symm (Fin.succOrderEmb 2)) (by
    ext i : 3
    fin_cases i <;> rfl)

example : ¬ Function.Injective repeated.hom.toOrderHom := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h rfl)

example : SemiSimplexCategory.homEquiv tailInclusion.left 0 = 1 := rfl

example : ((SemiSimplexOver.prependZero ⦋2⦌).obj repeated).hom.toOrderHom 0 = 0 ∧
    ((SemiSimplexOver.prependZero ⦋2⦌).obj repeated).hom.toOrderHom 1 = 2 ∧
    ((SemiSimplexOver.prependZero ⦋2⦌).obj repeated).hom.toOrderHom 2 = 2 :=
  ⟨rfl, rfl, rfl⟩

example : ((SemiSimplexOver.prependZero ⦋2⦌).obj longer).hom.toOrderHom 1 = 1 := rfl

example : SemiSimplexCategory.homEquiv
      ((SemiSimplexOver.prependZero ⦋2⦌).map tailInclusion).left 0 = 0 ∧
    SemiSimplexCategory.homEquiv
      ((SemiSimplexOver.prependZero ⦋2⦌).map tailInclusion).left 1 = 2 ∧
    SemiSimplexCategory.homEquiv
      ((SemiSimplexOver.prependZero ⦋2⦌).map tailInclusion).left 2 = 3 :=
  ⟨rfl, rfl, rfl⟩

example : SemiSimplexCategory.toSimplexCategory.map
      ((SemiSimplexOver.prependZero ⦋2⦌).map tailInclusion).left ≫
    ((SemiSimplexOver.prependZero ⦋2⦌).obj longer).hom =
      ((SemiSimplexOver.prependZero ⦋2⦌).obj repeated).hom :=
  CostructuredArrow.w _

example : tailInclusion ≫ (SemiSimplexOver.inclusionToPrependZero ⦋2⦌).app longer =
    (SemiSimplexOver.inclusionToPrependZero ⦋2⦌).app repeated ≫
      (SemiSimplexOver.prependZero ⦋2⦌).map tailInclusion :=
  (SemiSimplexOver.inclusionToPrependZero ⦋2⦌).naturality tailInclusion

example : ((costructuredArrowOpEquivalence SemiSimplexCategory.toSimplexCategory ⦋2⦌).functor.obj
      (op repeated)).hom = repeated.hom.op := rfl

private abbrev raisedInclusion : AsSmall.{1} SemiSimplexCategoryᵒᵖ ⥤
    AsSmall.{1} SimplexCategoryᵒᵖ :=
  AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory.op ⋙ AsSmall.up

private abbrev simplexFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (0 : Fin 2)

private theorem simplexFace_mono : Mono simplexFace :=
  inferInstanceAs (Mono (SimplexCategory.δ (0 : Fin 2)))

private def semisimplexFace : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋0⦌ₛ ⦋1⦌ₛ simplexFace simplexFace_mono

private def raisedFace : (nerve (AsSmall.{1} SemiSimplexCategoryᵒᵖ)) _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map semisimplexFace.op)

/-- The cofinal map in universe one evaluates to the actual opposite last-vertex inclusion. -/
example : IsCofinal (nerveMap raisedInclusion) ∧
    (nerveMap raisedInclusion).app (op ⦋1⦌) raisedFace =
      ComposableArrows.mk₁ (AsSmall.up.map simplexFace.op) := by
  refine ⟨isCofinal_nerveMap_asSmall_op_toSimplexCategory, ?_⟩
  rw [raisedFace, nerveMap_app_mk₁]
  exact congrArg
    (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ ComposableArrows.mk₁
      ((AsSmall.up : SimplexCategoryᵒᵖ ⥤ AsSmall.{1} SimplexCategoryᵒᵖ).map f.op))
    (@SemiSimplexCategory.toSimplexCategory_map_homOfMono ⦋0⦌ₛ ⦋1⦌ₛ simplexFace simplexFace_mono)

end HigherToposTheory.Examples.SemiSimplexCofinality
