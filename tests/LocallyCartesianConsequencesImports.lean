import HigherToposTheory.Chapter2.LocallyCartesianConsequences

/-!
Narrow-import regressions for HTT Corollary 2.4.2.10, Proposition 2.4.2.11 and Remarks 2.4.2.13
and 2.4.2.14. Run with
`lake env lean -DwarningAsError=true tests/LocallyCartesianConsequencesImports.lean` after
building the Book.
-/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCartesianConsequencesImportTests

noncomputable section

/-! Triangles on Cartesian and locally Cartesian edges. -/

/-! Corollary 2.4.2.10. -/

/-! Proposition 2.4.2.11. -/

section Fiberwise

variable {X Y S : SSet.{u}} {r : X ⟶ Y} {q : Y ⟶ S} {p : X ⟶ S}

-- The full statement, with the source's hypothesis that `q` is a locally Cartesian fibration.
example (w : r ≫ q = p) (hp : IsLocallyCartesianFibration p)
    (_hq : IsLocallyCartesianFibration q) [InnerFibration r]
    (h2 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e →
      IsLocallyCartesianEdge q (e ≫ r))
    (h3 : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, IsLocallyCartesianFibration (baseChangeMap w s)) :
    IsLocallyCartesianFibration r ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
      (IsLocallyCartesianEdge r e ↔
        ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ σ = e ∧
          σ ≫ p = stdSimplex.σ 0 ≫ e ≫ p ∧ IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) ∧
          ∃ e' : (Δ[1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ 1 ≫ e ≫ p),
            e' ≫ pullback.fst _ _ = stdSimplex.δ 2 ≫ σ ∧
              IsLocallyCartesianEdge (baseChangeMap w (stdSimplex.δ 1 ≫ e ≫ p)) e') :=
  isLocallyCartesianFibration_and_isLocallyCartesianEdge_iff_of_fiberwise w hp h2 h3

end Fiberwise

/-! Remark 2.4.2.13. -/

/-! Remark 2.4.2.14. -/

end

end LocallyCartesianConsequencesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.IsCartesianEdge.exists_triangle,
  ``HigherToposTheory.IsLocallyCartesianEdge.exists_triangle,
  ``HigherToposTheory.isCartesianFibration_iff_forall_stdSimplex,
  ``HigherToposTheory.isPullback_baseChangeMap,
  ``HigherToposTheory.innerFibration_baseChangeMap,
  ``HigherToposTheory.isLocallyCartesianEdge_baseChangeMap_iff,
  ``HigherToposTheory.isLocallyCartesianEdge_first_iff_long_of_fiberwise,
  ``HigherToposTheory.isLocallyCartesianFibration_of_fiberwise,
  ``HigherToposTheory.isCartesianEdge_of_isLocallyCartesianEdge_of_triangle,
  ``HigherToposTheory.isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge_of_quasicategory,
  ``HigherToposTheory.isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge,
  ``HigherToposTheory.isCartesianEdge_first_of_isLocallyCartesianEdge_long,
  ``HigherToposTheory.isCartesianEdge_long_of_isLocallyCartesianEdge_first,
  ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_first_iff_long]
