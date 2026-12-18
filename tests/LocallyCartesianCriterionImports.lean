import HigherToposTheory.Chapter2.LocallyCartesianCriterion

/-!
Narrow-import regressions for HTT Lemma 2.4.2.7 and Proposition 2.4.2.8. Run with
`lake env lean -DwarningAsError=true tests/LocallyCartesianCriterionImports.lean` after building
the Book.
-/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCartesianCriterionImportTests

noncomputable section

/-! Lemma 2.4.2.7, all three conditions, for a locally Cartesian fibration. -/

/-! Proposition 2.4.2.8. -/

/-! Base change. -/

/-! Strict overcategory fibers. -/

example {l m : ℕ} (r : (Δ[l] : SSet.{u}) ⟶ Δ[m]) (v : (Δ[0] : SSet.{u}) ⟶ Δ[m]) :
    Nonempty ((simplicialOvercategoryFiber r v) _⦋0⦌) ↔
      SSet.yonedaEquiv v 0 ≤ SSet.yonedaEquiv r 0 :=
  ⟨fun ⟨x⟩ ↦ le_of_simplicialOvercategoryFiber_stdSimplex r v x,
    nonempty_simplicialOvercategoryFiber_stdSimplex r v⟩

example {K P X T S : SSet.{u}} {a : P ⟶ X} {b : P ⟶ T} {p : X ⟶ S} {k : T ⟶ S}
    (h : IsPullback a b p k) (r : K ⟶ P) (z : (Δ[0] : SSet.{u}) ⟶ P) :
    IsPullback (simplicialOvercategoryFiberChange r (𝟙 K) a (r := r ≫ a) (by simp) z)
      (simplicialOvercategoryFiberChange r (𝟙 K) b (r := r ≫ b) (by simp) z)
      (simplicialOvercategoryFiberChange (r ≫ a) (𝟙 K) p (r := r ≫ a ≫ p) (by simp) (z ≫ a))
      (simplicialOvercategoryFiberChange (r ≫ b) (𝟙 K) k (r := r ≫ a ≫ p) (by simp [h.w])
          (z ≫ b) ≫
        (simplicialOvercategoryFiberCongr rfl
          (by rw [Category.assoc, Category.assoc, h.w])).hom) :=
  isPullback_simplicialOvercategoryFiberChange h r _ _ _ _ z

/-! Restriction to the target over a vertex. -/

end

end LocallyCartesianCriterionImportTests

example : List Lean.Name := [
  ``HigherToposTheory.IsLocallyCartesianFibration.isCartesianEdge_tfae,
  ``HigherToposTheory.IsLocallyCartesianFibration.isCartesianEdge_of_forall_long_of_first,
  ``HigherToposTheory.isCartesianEdge_of_forall_long_of_first_stdSimplex,
  ``HigherToposTheory.IsLocallyCartesianFibration.isCartesianFibration_tfae,
  ``HigherToposTheory.IsLocallyCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge_of_forall_long,
  ``HigherToposTheory.IsLocallyCartesianFibration.of_isPullback,
  ``HigherToposTheory.forall_long_of_first_of_isPullback,
  ``HigherToposTheory.subsingleton_simplicialOvercategoryFiber_stdSimplex,
  ``HigherToposTheory.trivialKanFibrations_cartesianEdgeFiberSquareTop_iff,
  ``HigherToposTheory.trivialKanFibrations_cartesianEdgeFiberSquareTop_of_triangle,
  ``HigherToposTheory.trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge]
