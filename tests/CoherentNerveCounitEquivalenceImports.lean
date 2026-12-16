module
import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence

/-!
Narrow-import API checks for HTT Theorem 2.2.0.1, Theorem 1.1.5.13 and the passage to the nerve
in Remark 1.2.12.2. Run with
`lake env lean -DwarningAsError=true tests/CoherentNerveCounitEquivalenceImports.lean` after
building the Book. This file is itself a module, so it sees only what
`CoherentNerveCounitEquivalence` exports.
-/

open CategoryTheory EnrichedCategory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace CoherentNerveCounitEquivalenceImportTests

noncomputable section

/-! (a) Simplicial categories whose hom objects are Kan complexes. -/

example (C : SmallSimplicialCategory.{u}) [∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex] (X Y : C) :
    simplicialGeometricWeakEquivalences ((coherentRealizationAdjunction.counit.app C).map
      (vertex coherentRealization coherentRealizationObjectsIso
        ((coherentNerveVertexEquiv C).symm X))
      (vertex coherentRealization coherentRealizationObjectsIso
        ((coherentNerveVertexEquiv C).symm Y))) :=
  coherentNerveCounit_geometricWeakEquivalence C X Y

example (C : SmallSimplicialCategory.{u}) [∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex] :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationAdjunction.counit.app C) :=
  coherentNerveCounit_isGeometricEquivalence C

example (C : SmallSimplicialCategory.{u}) [∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex] (X : C) :
    (IsHFinal X ↔ SimplicialMap.IsHFinal ((coherentNerveVertexEquiv C).symm X)) ∧
      (IsHInitial X ↔ SimplicialMap.IsHInitial ((coherentNerveVertexEquiv C).symm X)) :=
  ⟨isHFinal_iff_isHFinal_coherentNerve C X, isHInitial_iff_isHInitial_coherentNerve C X⟩

/-! (b) Topological categories. -/

example (C : TopologicalCategory.{u, u}) (X Y : C) :
    cgWeakEquivalences ((topologicalCoherentRealizationAdjunction.counit.app C).map
      (vertex coherentRealization coherentRealizationObjectsIso
        ((topologicalNerveVertexEquiv C).symm X))
      (vertex coherentRealization coherentRealizationObjectsIso
        ((topologicalNerveVertexEquiv C).symm Y))) :=
  topologicalCoherentRealizationCounit_weakEquivalence C X Y

example (C : TopologicalCategory.{u, u}) :
    EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (topologicalCoherentRealizationAdjunction.counit.app C)) :=
  topologicalCoherentRealizationCounit_isGeometricEquivalence C

example (C : TopologicalCategory.{u, u}) (X : C) :
    (TopologicalCategory.IsHFinal X ↔
        SimplicialMap.IsHFinal ((topologicalNerveVertexEquiv C).symm X)) ∧
      (TopologicalCategory.IsHInitial X ↔
        SimplicialMap.IsHInitial ((topologicalNerveVertexEquiv C).symm X)) :=
  ⟨TopologicalCategory.isHFinal_iff_isHFinal_topologicalNerve C X,
    TopologicalCategory.isHInitial_iff_isHInitial_topologicalNerve C X⟩

end

end CoherentNerveCounitEquivalenceImportTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.coherentNerveCounit_geometricWeakEquivalence,
  ``HigherToposTheory.coherentNerveCounit_isGeometricEquivalence,
  ``HigherToposTheory.isHFinal_iff_isHFinal_coherentNerve,
  ``HigherToposTheory.isHInitial_iff_isHInitial_coherentNerve,
  ``HigherToposTheory.topologicalCoherentRealizationCounit_weakEquivalence,
  ``HigherToposTheory.topologicalCoherentRealizationCounit_isGeometricEquivalence,
  ``HigherToposTheory.TopologicalCategory.isHFinal_iff_isHFinal_topologicalNerve,
  ``HigherToposTheory.TopologicalCategory.isHInitial_iff_isHInitial_topologicalNerve]
