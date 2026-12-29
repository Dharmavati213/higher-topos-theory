import HigherToposTheory.Chapter2.ArrowBifibrations

/-!
Narrow-import regressions for HTT Proposition 2.4.7.10 and Corollaries 2.4.7.11 and 2.4.7.12. Run
with `lake env lean -DwarningAsError=true tests/ArrowBifibrationsImports.lean` after building the
Book.
-/

open CategoryTheory Limits HigherToposTheory SSet CartesianMonoidalCategory MonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint sectionSpace)
open scoped Simplicial

universe u

namespace ArrowBifibrationsImportTests

noncomputable section

open SSet.HomotopyCategory (homMk)

/-! The relative prisms. -/

example (m n : ℕ) : ((lastOuterHornPrismCorner.{u} m n).1 : (Δ[m + 1] ⊗ Δ[n + 1] : SSet.{u}) _⦋1⦌) =
    (stdSimplex.objEquiv.symm
      (SimplexCategory.mkOfLe (Fin.last m).castSucc (Fin.last (m + 1)) (Fin.le_last _)),
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ (Fin.last (n + 1)))) :=
  rfl

/-! Proposition 2.4.7.10. -/

example {M : SSet.{u}} (q : M ⟶ Δ[1]) :
    correspondenceSections q = sectionSpace q (𝟙 Δ[1]) := rfl

example {M : SSet.{u}} (q : M ⟶ Δ[1]) (i : Fin 2) :
    correspondenceFiber q i =
      pullback q (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := rfl

-- The target comes first.
example {M : SSet.{u}} (q : M ⟶ Δ[1]) :
    correspondenceEndpoints q =
      lift (correspondenceEvaluation q 1) (correspondenceEvaluation q 0) := rfl

/-! Base change. -/

/-! Corollary 2.4.7.11. -/

example (C : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj C ≅ correspondenceSections (snd C Δ[1]) :=
  arrowSectionsIso C

example (C : SSet.{u}) (i : Fin 2) : C ≅ correspondenceFiber (snd C Δ[1]) i :=
  productFiberIso C i

/-! Corollary 2.4.7.12. -/

example {C D : SSet.{u}} (f : C ⟶ D) :
    arrowTargetPullbackSource f = pullback.fst (arrowEndpoint D 1) f ≫ arrowEndpoint D 0 := rfl

end

end ArrowBifibrationsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.hasLift_lastOuterHornPrism_of_invStruct,
  ``HigherToposTheory.comp_correspondenceEvaluation_fst,
  ``HigherToposTheory.sectionsCylinder_comp,
  ``HigherToposTheory.isBifibration_correspondenceEndpoints,
  ``HigherToposTheory.IsBifibration.of_isPullback,
  ``HigherToposTheory.isBifibration_arrowEndpoint,
  ``HigherToposTheory.isBifibration_arrowTargetPullbackProj,
  ``HigherToposTheory.isCartesianFibration_arrowTargetPullbackSource,
  ``HigherToposTheory.isCartesianEdge_arrowTargetPullbackSource_iff,
  ``HigherToposTheory.isCartesianEdge_arrowTargetPullbackSource_iff_isIso]
