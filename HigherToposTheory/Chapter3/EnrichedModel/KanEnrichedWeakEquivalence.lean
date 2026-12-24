module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.TopologicalEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedWeakEquivalences

/-!
# Geometric equivalences in the Kan enriched model

[HTT Remark A.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=875),
April 2017, printed p. 857.
-/

public section

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.EnrichedModel

universe u v

attribute [local instance] enrichedCategory

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

local instance : (weakEquivalences SSet.{u}).IsMonoidal := by
  change simplicialGeometricWeakEquivalences.{u}.IsMonoidal
  infer_instance

variable {C D : EnrichedCat.{u, u + 1, v} SSet.{u}}

/-- Definition A.3.2.1 for the Kan model uses the geometric weak equivalences
on the original hom maps and the essential image of the original homotopy functor. -/
theorem enrichedWeakEquivalences_kan_iff_geometric (F : C ⟶ D) :
    enrichedWeakEquivalences SSet.{u} F ↔ SimplicialFunctor.IsGeometricEquivalence F := by
  have htransport : transport (homotopyBase SSet.{u}) F = simplicialGeometricHomotopyFunctor F := by
    rfl
  unfold enrichedWeakEquivalences
  rw [htransport]
  refine (and_congr ?_ (SimplicialFunctor.isEssentiallySurjective_iff_geometric F).symm).trans
    (SimplicialFunctor.isGeometricEquivalence_iff F).symm
  exact (forall₂_congr fun x y ↦
      (weakEquivalence_iff (F.map x y)).trans
        (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (F.map x y))).trans
    (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory F).symm

/-- HTT Remark A.3.2.2. The Kan enriched weak class agrees with the equivalence
of §1.1.3 on the actual compactly generated realization of the enriched functor. -/
theorem enrichedWeakEquivalences_kan_iff_realization (F : C ⟶ D) :
    enrichedWeakEquivalences SSet.{u} F ↔
      TopologicalCategory.IsGeometricEquivalence (cgRealizationEnrichedFunctor F) :=
  (enrichedWeakEquivalences_kan_iff_geometric F).trans
    (SimplicialFunctor.isGeometricEquivalence_iff_realization F)

end HigherToposTheory.EnrichedModel
