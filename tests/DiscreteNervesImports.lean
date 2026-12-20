module

import HigherToposTheory.Chapter1.DiscreteNerves
import HigherToposTheory.Chapter1.NerveWarning

open CategoryTheory HigherToposTheory

/-- The comparison is a morphism of small simplicial categories out of the constant enrichment. -/
noncomputable example (C : Type) [SmallCategory C] :
    discreteSimplicialCategory (Cat.of C) ⟶
      EnrichedCat.of SSet.{0} (singularEnrichment (TopologicalCategory.discreteTopologicalCategory C)) :=
  discreteSingularComparison C

example : List Lean.Name := [
  ``HigherToposTheory.discreteSingularComparison,
  ``HigherToposTheory.isIso_discreteSingularComparison_map,
  ``HigherToposTheory.isIso_simplicialNerveFunctor_map_discreteSingularComparison,
  ``HigherToposTheory.discreteTopologicalNerveIso,
  ``HigherToposTheory.discreteTopologicalNerveIso_hom,
  ``HigherToposTheory.exists_innerHorn_two_fillers_simplicialThickening,
  ``HigherToposTheory.simplicialNerve_simplicialThickening_not_iso_nerve,
  ``HigherToposTheory.simplicialNerve_simplicialThickening_not_iso_ordinaryNerve,
  ``HigherToposTheory.exists_innerHorn_two_fillers_realizedThickening,
  ``HigherToposTheory.topologicalNerve_realizedThickening_not_iso_nerve,
  ``HigherToposTheory.topologicalNerve_realizedThickening_not_iso_ordinaryNerve]
