import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories

/-!
Narrow-import regressions for HTT Remark 3.1.1.10 and Proposition 3.1.1.11. Run with
`lake env lean -DwarningAsError=true tests/MarkedAnodyneOvercategoriesImports.lean` after building
the Book.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace MarkedAnodyneOvercategoriesImportTests

noncomputable section

/-! Remark 3.1.1.10. -/

/-! Joined lifting problems. -/

example {K L A B X S : SSet.{u}} {j : K ⟶ L} {k : A ⟶ B} {p : X ⟶ S}
    (P : JoinLiftingProblem j k p) : P.HasLift ↔
      ∃ l : simplicialJoin L B ⟶ X, simplicialJoinBifunctor.map (j ×ₘ 𝟙 B) ≫ l = P.left ∧
        simplicialJoinBifunctor.map (𝟙 L ×ₘ k) ≫ l = P.right ∧ l ≫ p = P.base :=
  Iff.rfl

/-! Proposition 3.1.1.11. -/

-- The comparison is the induced map `X/q ⟶ X/q₀ ×_{S/pq₀} S/pq` with `q₀ = f ≫ q`.
example {A B : MarkedSSet.{u}} (f : A ⟶ B) {X S : SSet.{u}} (p : X ⟶ S) (q : B.obj ⟶ X) :
    simplicialOvercategoryRelativeComparison f.hom q p ≫ pullback.fst _ _ =
      simplicialOvercategoryRestrict (p := q) (r := f.hom ≫ q) f.hom rfl :=
  simplicialOvercategoryRelativeComparison_fst _ _ _

end

end MarkedAnodyneOvercategoriesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural,
  ``HigherToposTheory.JoinLiftingProblem.hasLift_of_ofUndercategory,
  ``HigherToposTheory.MarkedSSet.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne]
