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
is an equivalence, so two-out-of-three makes the realized unit one as well. Remark 1.1.5.17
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

* `GeometricFunctorInvariance.isEquivalence_of_comp_right`: two-out-of-three for equivalences of
  enriched categories over any monoidal base. If `E` and `F.comp V E` are equivalences, then so
  is `F`.
* `topologicalCoherentRealizationUnit_isCategoricalEquivalence`: the unit S ⟶ N|C[S]| is a
  categorical equivalence.
* `topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence` and
  `SimplicialMap.exists_isCategoricalEquivalence_quasicategory`: Remark 1.1.5.18.
-/

public section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories

universe u v u₁ u₂ u₃

namespace HigherToposTheory

noncomputable section

/-! ### Two-out-of-three for enriched equivalences -/

namespace GeometricFunctorInvariance

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The identity enriched functor is an equivalence. -/
theorem isEquivalence_id (A : Type u₁) [EnrichedCategory V A] :
    EnrichedEquivalence.IsEquivalence (EnrichedFunctor.id V A) :=
  (EnrichedEquivalence.isEquivalence_iff _).2
    ⟨fun _ _ ↦ IsIso.id _, ⟨fun y ↦ ⟨y, ⟨Iso.refl _⟩⟩⟩⟩

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]

/-- Two-out-of-three for enriched equivalences: if `E` and `F.comp V E` are equivalences, then
so is `F`. -/
theorem isEquivalence_of_comp_right (F : EnrichedFunctor V A B) (E : EnrichedFunctor V B C)
    (equivE : EnrichedEquivalence.IsEquivalence E)
    (equivFE : EnrichedEquivalence.IsEquivalence (F.comp V E)) :
    EnrichedEquivalence.IsEquivalence F := by
  have h := postcomp_iff F E equivE
  obtain ⟨ff, es⟩ := (EnrichedEquivalence.isEquivalence_iff _).1 equivFE
  exact (EnrichedEquivalence.isEquivalence_iff F).2 ⟨h.1.1 ff, h.2.1 es⟩

end GeometricFunctorInvariance

namespace TopologicalCategory

/-- The identity functor of a topological category is an equivalence in the sense of HTT
Definition 1.1.3.6. -/
theorem isGeometricEquivalence_id (A : TopologicalCategory.{u, u₁}) :
    EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} A)) := by
  have hid : geometricHomotopyFunctor (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} A) =
      EnrichedFunctor.id _ _ :=
    enrichedFunctorTransport_id _
  rw [hid]
  exact GeometricFunctorInvariance.isEquivalence_id _

variable {A : TopologicalCategory.{u, u₁}} {B : TopologicalCategory.{u, u₂}}
  {C : TopologicalCategory.{u, u₃}}

/-- Two-out-of-three for topological functors: if `E` and `F.comp _ E` are equivalences in the
sense of HTT Definition 1.1.3.6, then so is `F`. -/
theorem isGeometricEquivalence_of_comp_right
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} A B)
    (E : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} B C)
    (equivE : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor E))
    (equivFE : EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (F.comp CompactlyGeneratedWeakHausdorff.{u} E))) :
    EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) := by
  have hcomp : geometricHomotopyFunctor (F.comp CompactlyGeneratedWeakHausdorff.{u} E) =
      (geometricHomotopyFunctor F).comp _ (geometricHomotopyFunctor E) :=
    enrichedFunctorTransport_comp _ F E
  rw [hcomp] at equivFE
  exact GeometricFunctorInvariance.isEquivalence_of_comp_right _ _ equivE equivFE

end TopologicalCategory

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
