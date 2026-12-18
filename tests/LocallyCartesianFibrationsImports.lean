import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
Narrow-import regressions for HTT Corollary 2.4.2.5, Definition 2.4.2.6 and Lemma 2.4.2.7. Run
with `lake env lean -DwarningAsError=true tests/LocallyCartesianFibrationsImports.lean` after
building the Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCartesianFibrationsImportTests

noncomputable section

/-! Cartesian edges over standard simplices. -/

example (n : ℕ) : (Δ[n] : SSet.{u}).Quasicategory := inferInstance

/-! Corollary 2.4.2.5. -/

/-! Definition 2.4.2.6. -/

example {X S : SSet.{u}} (p : X ⟶ S) :
    IsLocallyCartesianFibration p ↔
      InnerFibration p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCartesianFibration (pullback.snd p e) :=
  Iff.rfl

/-! Lemma 2.4.2.7. -/

end

end LocallyCartesianFibrationsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isCartesianEdge_of_forall_stdSimplex,
  ``HigherToposTheory.IsCartesianFibration.isLocallyCartesianEdge_iff,
  ``HigherToposTheory.isLocallyCartesianEdge_const,
  ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_const,
  ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_first_iff_long,
  ``HigherToposTheory.mem_cartesianEdgeSubcomplex_iff,
  ``HigherToposTheory.IsCartesianFibration.mem_cartesianEdgeSubcomplex_iff,
  ``HigherToposTheory.IsCartesianFibration.isRightFibration_cartesianEdgeSubcomplex,
  ``HigherToposTheory.isLocallyCartesianFibration_iff,
  ``HigherToposTheory.IsCartesianFibration.isLocallyCartesianFibration,
  ``HigherToposTheory.isLocallyCartesianEdge_iff_isCartesianEdge_pullback,
  ``HigherToposTheory.IsCartesianEdge.isLocallyCartesianEdge_first_iff_long,
  ``HigherToposTheory.isLocallyCartesianEdge_long_of_first_of_forall_iff,
  ``HigherToposTheory.isLocallyCartesianEdge_of_forall_long_of_first,
  ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_of_forall_long_of_first,
  ``HigherToposTheory.IsLocallyCartesianFibration.isCartesianFibration,
  ``HigherToposTheory.IsCartesianFibration.isLocallyCartesianEdge_long,
  ``HigherToposTheory.IsLocallyCartesianFibration.isLocallyCartesianEdge_long]
