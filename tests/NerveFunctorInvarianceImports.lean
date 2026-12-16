module
import HigherToposTheory.Chapter4.NerveFunctorInvariance

/-!
Narrow-import API checks for the nerve clauses of HTT Remark 1.2.10.2 and for the adjoint
criterion in the proof of HTT Theorem 2.2.5.1. Run with
`lake env lean -DwarningAsError=true tests/NerveFunctorInvarianceImports.lean` after building
the Book. This file is itself a module, so it sees only what `NerveFunctorInvariance` exports.
-/

open CategoryTheory EnrichedCategory HigherToposTheory SSet
open LeanFormalizations.Quasicategories

universe u

namespace NerveFunctorInvarianceImportTests

noncomputable section

/-! (a) From a simplicial set S to |C[S]|. -/

example {X Y : SSet.{u}} (f : X ⟶ Y) :
    (SimplicialMap.IsFullyFaithful f ↔
        TopologicalCategory.IsFullyFaithful (topologicalCoherentRealization.map f)) ∧
      (SimplicialMap.IsEssentiallySurjective f ↔
        TopologicalCategory.IsEssentiallySurjective (topologicalCoherentRealization.map f)) :=
  ⟨SimplicialMap.isFullyFaithful_iff_topological f,
    SimplicialMap.isEssentiallySurjective_iff_topological f⟩

/-! (b) Simplicial categories whose hom objects are Kan complexes. -/

section Simplicial

variable {C D : SmallSimplicialCategory.{u}}
  [∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex] [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]

example (F : C ⟶ D) :
    SimplicialFunctor.IsFullyFaithful F ↔
      SimplicialMap.IsFullyFaithful (simplicialNerveFunctor.map F) :=
  SimplicialFunctor.isFullyFaithful_iff_coherentNerve F

example (F : C ⟶ D) :
    SimplicialFunctor.IsEssentiallySurjective F ↔
      SimplicialMap.IsEssentiallySurjective (simplicialNerveFunctor.map F) :=
  SimplicialFunctor.isEssentiallySurjective_iff_coherentNerve F

example (F : C ⟶ D) :
    SimplicialFunctor.IsGeometricEquivalence F ↔
      SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map F) :=
  SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve F

-- Only `C` needs Kan hom objects, and `S` is arbitrary. The adjoint is C[u] followed by the counit.
example {S : SSet.{u}} (u : S ⟶ simplicialNerveFunctor.obj C) :
    SimplicialMap.IsCategoricalEquivalence u ↔
      SimplicialFunctor.IsGeometricEquivalence
        (coherentRealization.map u ≫ coherentRealizationAdjunction.counit.app C) :=
  SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct u

end Simplicial

/-! (c) Topological categories. -/

example {C D : TopologicalCategory.{u, u}} (F : C ⟶ D) :
    (TopologicalCategory.IsFullyFaithful F ↔
        SimplicialMap.IsFullyFaithful (topologicalNerveFunctor.map F)) ∧
      (TopologicalCategory.IsEssentiallySurjective F ↔
        SimplicialMap.IsEssentiallySurjective (topologicalNerveFunctor.map F)) ∧
      (EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) ↔
        SimplicialMap.IsCategoricalEquivalence (topologicalNerveFunctor.map F)) :=
  ⟨TopologicalCategory.isFullyFaithful_iff_topologicalNerve F,
    TopologicalCategory.isEssentiallySurjective_iff_topologicalNerve F,
    TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve F⟩

/-! (d) Simplicial categories without Kan hom objects reach a nerve through the realization of
their hom objects: the topological nerve of |C| is the coherent nerve of Sing |C|. -/

example {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    (SimplicialFunctor.IsFullyFaithful F ↔ SimplicialMap.IsFullyFaithful
        (topologicalNerveFunctor.map (cgRealizationEnrichmentFunctor.map F))) ∧
      (SimplicialFunctor.IsEssentiallySurjective F ↔ SimplicialMap.IsEssentiallySurjective
        (topologicalNerveFunctor.map (cgRealizationEnrichmentFunctor.map F))) :=
  ⟨(SimplicialFunctor.cgRealizationEnrichedFunctor_iff F).1.trans
      (TopologicalCategory.isFullyFaithful_iff_topologicalNerve _),
    (SimplicialFunctor.cgRealizationEnrichedFunctor_iff F).2.trans
      (TopologicalCategory.isEssentiallySurjective_iff_topologicalNerve _)⟩

end

end NerveFunctorInvarianceImportTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.SimplicialMap.isFullyFaithful_iff_topological,
  ``HigherToposTheory.SimplicialMap.isEssentiallySurjective_iff_topological,
  ``HigherToposTheory.SimplicialFunctor.isFullyFaithful_iff_coherentNerve,
  ``HigherToposTheory.SimplicialFunctor.isEssentiallySurjective_iff_coherentNerve,
  ``HigherToposTheory.SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct,
  ``HigherToposTheory.TopologicalCategory.isFullyFaithful_iff_topologicalNerve,
  ``HigherToposTheory.TopologicalCategory.isEssentiallySurjective_iff_topologicalNerve,
  ``HigherToposTheory.TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve]
