module

public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence

/-!
# The coherent nerve unit is a categorical equivalence

The paragraph after
[HTT Remark 1.1.5.17, printed p. 25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43)
(April 9, 2017) asserts that the adjunction between `topologicalCoherentRealization` (S ↦ |C[S]|)
and the topological nerve identifies simplicial sets up to categorical equivalence with
topological categories up to equivalence. The two halves are:

* for a topological category C, the counit |C[N(C)]| ⟶ C is an equivalence in the sense of
  Definition 1.1.3.6. This is `topologicalCoherentRealizationCounit_isGeometricEquivalence`, a
  restatement of Theorem 1.1.5.13;
* for a simplicial set S, the unit S ⟶ N|C[S]| is a categorical equivalence.

HTT calls the second half a formal consequence of the first, by Remark 1.1.5.17. This module
carries out that deduction. By a triangle identity of the adjunction, the realization
|C[S]| ⟶ |C[N|C[S]|]| of the unit followed by the counit at |C[S]| is the identity. The counit
is an equivalence, so two-out-of-three makes the realized unit one as well. That step is
`TopologicalCategory.isGeometricEquivalence_of_comp_right`, from
`HigherToposTheory.Chapter1.GeometricFunctorInvariance`. Remark 1.1.5.17
(`SimplicialMap.isCategoricalEquivalence_iff_topological`) then says the unit is a categorical
equivalence.

[HTT Remark 1.1.5.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43) follows: every
simplicial set S is categorically equivalent to N|C[S]|, and that nerve is a quasicategory by
Corollary 1.1.5.12 (`topologicalNerve_quasicategory`).

The counit result depends on Theorem 1.1.5.13. The Book proves that theorem through
Proposition 2.2.4.1 by a route that is not HTT's: Hebestreit, Heuts and Ruit, §6.2, with Dugger
and Spivak, §4 (see `HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence`). The adjunction
`topologicalCoherentRealizationAdjunction` keeps objects and hom spaces in the universe of the
simplicial set, so every statement here is about `S : SSet.{u}` and the topological category
|C[S]| of type `TopologicalCategory.{u, u}`.

## Main statements

* `topologicalCoherentRealizationUnit_isCategoricalEquivalence`: the unit S ⟶ N|C[S]| is a
  categorical equivalence.
* `topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence` and
  `SimplicialMap.exists_isCategoricalEquivalence_quasicategory`: Remark 1.1.5.18.
-/

public section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The unit -/

/-- The paragraph after **HTT Remark 1.1.5.17**: for every simplicial set `S` the unit
S ⟶ N|C[S]| of the topological nerve adjunction is a categorical equivalence. -/
theorem topologicalCoherentRealizationUnit_isCategoricalEquivalence (S : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence
      (topologicalCoherentRealizationAdjunction.unit.app S) := by
  let η := topologicalCoherentRealizationAdjunction.unit.app S
  let ε := topologicalCoherentRealizationAdjunction.counit.app
    (topologicalCoherentRealization.obj S)
  have triangle : EnrichedFunctor.comp CompactlyGeneratedWeakHausdorff.{u}
      (cgRealizationEnrichedFunctor (coherentRealization.map η)) ε =
        EnrichedFunctor.id _ _ :=
    topologicalCoherentRealizationAdjunction.left_triangle_components S
  rw [SimplicialMap.isCategoricalEquivalence_iff_topological]
  refine TopologicalCategory.isGeometricEquivalence_of_comp_right _ ε
    (topologicalCoherentRealizationCounit_isGeometricEquivalence _) ?_
  rw [triangle]
  exact TopologicalCategory.isGeometricEquivalence_id _

/-! ### HTT Remark 1.1.5.18 -/

/-- **HTT Remark 1.1.5.18**, in the explicit form: for every simplicial set `S` the topological
nerve N|C[S]| is a quasicategory, and the unit S ⟶ N|C[S]| is a categorical equivalence. -/
theorem topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence
    (S : SSet.{u}) :
    (topologicalNerve (topologicalCoherentRealization.obj S)).Quasicategory ∧
      SimplicialMap.IsCategoricalEquivalence
        (topologicalCoherentRealizationAdjunction.unit.app S) :=
  ⟨topologicalNerve_quasicategory _, topologicalCoherentRealizationUnit_isCategoricalEquivalence S⟩

/-- **HTT Remark 1.1.5.18.** Every simplicial set is categorically equivalent to a
quasicategory. The proof takes the quasicategory N|C[S]| and the unit S ⟶ N|C[S]|. -/
theorem SimplicialMap.exists_isCategoricalEquivalence_quasicategory (S : SSet.{u}) :
    ∃ (T : SSet.{u}) (f : S ⟶ T), T.Quasicategory ∧ IsCategoricalEquivalence f :=
  ⟨_, _, topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence S⟩

end

end HigherToposTheory
