module
import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence

/-!
Narrow-import API checks for the unit half of the paragraph after HTT Remark 1.1.5.17 and for
Remark 1.1.5.18. Run with
`lake env lean -DwarningAsError=true tests/CoherentNerveUnitEquivalenceImports.lean` after
building the Book. This file is itself a module, so it sees only what the two imported modules
export.

Section (a) checks the identity and two-out-of-three lemmas used by the unit proof. They live in
`HigherToposTheory.Chapter1.GeometricFunctorInvariance`, imported here to name their home. The
Chapter 4 module also re-exports them through its public imports. Section (b) checks the
statements of `CoherentNerveUnitEquivalence` itself.
-/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories

universe u v u₁ u₂ u₃

namespace CoherentNerveUnitEquivalenceImportTests

noncomputable section

/-! (a) Identity and two-out-of-three for enriched equivalences, from
`HigherToposTheory.Chapter1.GeometricFunctorInvariance`. -/

example {V : Type u} [Category.{v} V] [MonoidalCategory V] (A : Type u₁)
    [EnrichedCategory V A] : EnrichedEquivalence.IsEquivalence (EnrichedFunctor.id V A) :=
  GeometricFunctorInvariance.isEquivalence_id A

example {V : Type u} [Category.{v} V] [MonoidalCategory V] {A : Type u₁} {B : Type u₂}
    {C : Type u₃} [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]
    (F : EnrichedFunctor V A B) (E : EnrichedFunctor V B C)
    (equivE : EnrichedEquivalence.IsEquivalence E)
    (equivFE : EnrichedEquivalence.IsEquivalence (F.comp V E)) :
    EnrichedEquivalence.IsEquivalence F :=
  GeometricFunctorInvariance.isEquivalence_of_comp_right F E equivE equivFE

example (A : TopologicalCategory.{u, u₁}) :
    EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} A)) :=
  TopologicalCategory.isGeometricEquivalence_id A

example {A : TopologicalCategory.{u, u₁}} {B : TopologicalCategory.{u, u₂}}
    {C : TopologicalCategory.{u, u₃}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} A B)
    (E : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} B C)
    (equivE : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor E))
    (equivFE : EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (F.comp CompactlyGeneratedWeakHausdorff.{u} E))) :
    EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) :=
  TopologicalCategory.isGeometricEquivalence_of_comp_right F E equivE equivFE

/-! (b) The unit and Remark 1.1.5.18. -/

example (S : SSet.{u}) : SimplicialMap.IsCategoricalEquivalence
    (topologicalCoherentRealizationAdjunction.unit.app S :
      S ⟶ topologicalNerve (topologicalCoherentRealization.obj S)) :=
  topologicalCoherentRealizationUnit_isCategoricalEquivalence S

example (S : SSet.{u}) :
    (topologicalNerve (topologicalCoherentRealization.obj S)).Quasicategory ∧
      SimplicialMap.IsCategoricalEquivalence
        (topologicalCoherentRealizationAdjunction.unit.app S) :=
  topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence S

example (S : SSet.{u}) :
    ∃ (T : SSet.{u}) (f : S ⟶ T), T.Quasicategory ∧ SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.exists_isCategoricalEquivalence_quasicategory S

end

end CoherentNerveUnitEquivalenceImportTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.GeometricFunctorInvariance.isEquivalence_id,
  ``HigherToposTheory.GeometricFunctorInvariance.isEquivalence_of_comp_right,
  ``HigherToposTheory.TopologicalCategory.isGeometricEquivalence_id,
  ``HigherToposTheory.TopologicalCategory.isGeometricEquivalence_of_comp_right,
  ``HigherToposTheory.topologicalCoherentRealizationUnit_isCategoricalEquivalence,
  ``HigherToposTheory.topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence,
  ``HigherToposTheory.SimplicialMap.exists_isCategoricalEquivalence_quasicategory]
