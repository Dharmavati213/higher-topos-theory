module

import HigherToposTheory.Chapter4.JoinRealizationEquivalence
import HigherToposTheory.Chapter4.FatOvercategory

/-!
Narrow-import witnesses for HTT Corollaries 4.2.1.3 and 4.2.1.4 and Remark 4.2.1.9. Run with
`lake env lean -DwarningAsError=true tests/JoinRealizationEquivalenceImports.lean` after building
the Book.

Both modules expose their definitions and theorems without requiring `import HigherToposTheory`.
`FatOvercategory` exposes `fatJoinOverRight` and `fatOvercategory` so downstream modules can read
off the simplices and simplex-operator action directly, and `JoinRealizationEquivalence` exposes
the join invariance of Book categorical equivalences, the equivalence `C[X ⋆ Y] ⟶ C[X] ⋆ C[Y]`,
and the terminal cross-block right mapping space. This file is itself a module, so it sees only
what the two modules export.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace JoinRealizationEquivalenceImportTests

noncomputable section

-- The fat join over its right factor and the simplices of `X^{/p}` unfold.
example (K Y : SSet.{u}) : (fatJoinOverRight K).obj Y = Under.mk (fatJoinInr Y K) := rfl

example {K X : SSet.{u}} (p : K ⟶ X) (n : SimplexCategory) :
    (fatOvercategory p).obj (op n) =
      ((fatJoinOverRight K).obj (stdSimplex.obj n) ⟶ Under.mk p) := rfl

-- A downstream module computes the extension of a face or degeneracy of a simplex of `X^{/p}`.
example {K X : SSet.{u}} (p : K ⟶ X) {m n : SimplexCategory} (θ : m ⟶ n)
    (x : (fatOvercategory p).obj (op n)) :
    (fatOvercategorySimplexEquiv p m ((fatOvercategory p).map θ.op x)).val =
      fatJoin.map (stdSimplex.map θ) (𝟙 K) ≫
        Under.Hom.right (f := (fatJoinOverRight K).obj (stdSimplex.obj n)) (g := Under.mk p) x := by
  rw [fatOvercategorySimplexEquiv_naturality, fatOvercategorySimplexEquiv_apply]

-- The cross-block right mapping space witness is usable directly as a `Limits.IsTerminal`.
example {X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    IsTerminal
      (rightMappingSpace (C := simplicialJoin X Y)
        ((simplicialJoinInl X Y).app (op ⦋0⦌) x)
        ((simplicialJoinInr X Y).app (op ⦋0⦌) y)) :=
  isTerminal_rightMappingSpace_simplicialJoin x y

end

end JoinRealizationEquivalenceImportTests

/-! Resolve all remaining public names to check that the two modules export them. -/
example : List Lean.Name := [
  ``HigherToposTheory.isCategoricalEquivalence_simplicialJoin_map_of_isCategoricalEquivalence,
  ``HigherToposTheory.isFullyFaithful_simplicialCategoryJoin_map,
  ``HigherToposTheory.isEssentiallySurjective_simplicialCategoryJoin_map,
  ``HigherToposTheory.isEquivalence_simplicialCategoryJoin_map,
  ``HigherToposTheory.isTerminal_rightMappingSpace_simplicialJoin,
  ``HigherToposTheory.isEssentiallySurjective_coherentRealizationJoinComparison,
  ``HigherToposTheory.isEquivalence_coherentRealizationJoinComparison,
  ``HigherToposTheory.isFullyFaithful_coherentRealizationJoinComparison,
  ``HigherToposTheory.isGeometricEquivalence_coherentRealizationJoinComparison,
  ``HigherToposTheory.fatJoinOverRight,
  ``HigherToposTheory.fatJoinOverRight_preservesColimitsOfShape,
  ``HigherToposTheory.fatOvercategory,
  ``HigherToposTheory.fatOvercategorySimplexEquiv,
  ``HigherToposTheory.fatOvercategorySimplexEquiv_naturality,
  ``HigherToposTheory.fatOvercategorySimplexEquiv_apply,
  ``HigherToposTheory.fatOvercategorySimplexEquiv_symm_apply,
  ``HigherToposTheory.fatOvercategoryHomEquiv,
  ``HigherToposTheory.fatOvercategoryHomEquiv_naturality,
  ``HigherToposTheory.fatOvercategoryHomEquiv_stdSimplex,
  ``HigherToposTheory.fatOvercategoryProjection,
  ``HigherToposTheory.fatOvercategoryProjection_homEquiv,
  ``HigherToposTheory.fatOvercategoryComparison,
  ``HigherToposTheory.fatOvercategoryHomEquiv_comparison,
  ``HigherToposTheory.fatOvercategoryComparison_projection,
  ``HigherToposTheory.fatOvercategoryChange,
  ``HigherToposTheory.fatOvercategoryHomEquiv_change,
  ``HigherToposTheory.fatOvercategoryChange_projection,
  ``HigherToposTheory.relativeFatOvercategory,
  ``HigherToposTheory.fatOvercategoryRelativeComparison,
  ``HigherToposTheory.fatOvercategoryRelativeComparison_fst,
  ``HigherToposTheory.fatOvercategoryRelativeComparison_snd,
  ``HigherToposTheory.fatJoinOpIso,
  ``HigherToposTheory.fatJoinOpIso_inl,
  ``HigherToposTheory.fatJoinOpIso_inr,
  ``HigherToposTheory.fatJoinOpIso_naturality,
  ``HigherToposTheory.fatJoinOpIso_comparison,
  ``HigherToposTheory.fatOvercategoryOpIso,
  ``HigherToposTheory.fatOvercategoryOpIso_projection,
  ``HigherToposTheory.simplicialOvercategoryOpIso,
  ``HigherToposTheory.fatOvercategoryOpIso_comparison,
  ``HigherToposTheory.fatOvercategoryOpIso_change,
  ``HigherToposTheory.isRightFibration_fatOvercategoryProjection,
  ``HigherToposTheory.quasicategory_fatOvercategory,
  ``HigherToposTheory.categoricalEquivalences_fatOvercategoryComparison,
  ``HigherToposTheory.isCategoricalEquivalence_fatOvercategoryComparison,
  ``HigherToposTheory.isHFinal_fatOvercategoryComparison_iff,
  ``HigherToposTheory.exists_isHFinal_simplicialOvercategory_iff,
  ``HigherToposTheory.isRightFibration_fatOvercategoryRelativeComparison,
  ``HigherToposTheory.isRightFibration_fatOvercategoryRelativeComparison_of_hasLiftingProperty,
  ``HigherToposTheory.fatOvercategoryFiber,
  ``HigherToposTheory.fatOvercategoryFiberComparison,
  ``HigherToposTheory.fatOvercategoryFiberComparison_fst,
  ``HigherToposTheory.fatOvercategoryFiberComparison_snd,
  ``HigherToposTheory.kanComplex_fatOvercategoryFiber,
  ``HigherToposTheory.hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison]
