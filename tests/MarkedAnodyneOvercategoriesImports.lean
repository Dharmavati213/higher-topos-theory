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

example (Y : MarkedSSet.{u}) {S : SSet.{u}} (p : Y.obj ⟶ S) :
    markedAnodyne.rlp ((sharpHomEquiv Y S).symm p) ↔
      ∃ hp : IsCartesianFibration p, Y = natural p hp :=
  rlp_markedAnodyne_toSharp_iff_eq_natural Y p

/-! Joined lifting problems. -/

example {K L A B X S : SSet.{u}} {j : K ⟶ L} {k : A ⟶ B} {p : X ⟶ S}
    (P : JoinLiftingProblem j k p) : P.HasLift ↔
      ∃ l : simplicialJoin L B ⟶ X, simplicialJoinBifunctor.map (j ×ₘ 𝟙 B) ≫ l = P.left ∧
        simplicialJoinBifunctor.map (𝟙 L ×ₘ k) ≫ l = P.right ∧ l ≫ p = P.base :=
  Iff.rfl

example {K L A B X S : SSet.{u}} {j : K ⟶ L} {k : A ⟶ B} {p : X ⟶ S} {σ : L ⟶ X}
    {t : A ⟶ simplicialUndercategory σ} {b : B ⟶ relativeSimplicialUndercategory j σ p}
    (sq : CommSq t k (simplicialUndercategoryRelativeComparison j σ p) b)
    (h : (JoinLiftingProblem.ofUndercategory sq).HasLift) : sq.HasLift :=
  JoinLiftingProblem.hasLift_of_ofUndercategory sq h

/-! Proposition 3.1.1.11. -/

example {A B : MarkedSSet.{u}} {f : A ⟶ B} (hf : markedAnodyne f) {X S : SSet.{u}} (p : X ⟶ S)
    [InnerFibration p] (q : B.obj ⟶ X) (hq : ∀ e ∈ B.marked, IsCartesianEdge p (e ≫ q)) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison f.hom q p) :=
  trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne hf p q hq

-- The comparison is the induced map `X/q ⟶ X/q₀ ×_{S/pq₀} S/pq` with `q₀ = f ≫ q`.
example {A B : MarkedSSet.{u}} (f : A ⟶ B) {X S : SSet.{u}} (p : X ⟶ S) (q : B.obj ⟶ X) :
    simplicialOvercategoryRelativeComparison f.hom q p ≫ pullback.fst _ _ =
      simplicialOvercategoryRestrict (p := q) (r := f.hom ≫ q) f.hom rfl :=
  simplicialOvercategoryRelativeComparison_fst _ _ _

end

end MarkedAnodyneOvercategoriesImportTests
