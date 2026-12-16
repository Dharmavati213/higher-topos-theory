module

public import HigherToposTheory.Chapter2.HFinalInvariance
public import HigherToposTheory.Chapter2.TopologicalNerveCounit
import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import HigherToposTheory.Chapter4.NecklaceNormalForm

/-!
# The coherent nerve counit is an equivalence

[HTT Theorem 2.2.0.1, printed p. 72](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=90)
(April 9, 2017): when every hom object of a simplicial category C is a Kan complex, the counit
C[N(C)] ⟶ C is a weak homotopy equivalence on each hom object.
[HTT Theorem 1.1.5.13, printed p. 25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43)
is the topological form: for a topological category C the counit |C[N(C)]| ⟶ C is a weak
homotopy equivalence on each hom space. The paragraph after Remark 1.1.5.17 restates it: this
counit is an equivalence in the sense of Definition 1.1.3.6.

The Book obtains both from Proposition 2.2.4.1, which is proved for every quasicategory as
`simplicialGeometricWeakEquivalences_rightMappingComparison`. For a locally Kan C the nerve is a
quasicategory. The criterion
`coherentNerveCounit_geometricWeakEquivalence_iff_rightMappingComparison` says that the counit
on a hom object is a weak equivalence exactly when the map of Proposition 2.2.4.1 for the
corresponding vertices is one. This is the reduction made at the start of HTT §2.2.4. The
topological form uses the analogous criterion
`topologicalCoherentRealizationCounit_weakEquivalence_iff_rightMappingComparison`, which first
passes to the simplicial counit of the singular enrichment of C, the step taken at the start of
HTT §2.2. The proof of Proposition 2.2.4.1 itself is not the one in HTT: it follows Hebestreit,
Heuts and Ruit, §6.2, together with Dugger and Spivak, §4 (see
`HigherToposTheory.Chapter4.NecklaceNormalForm`).

Both counits come from adjunctions whose left adjoints keep objects and homs in the universe of
the simplicial set. In `coherentRealizationAdjunction` the left adjoint is
`coherentRealization : SSet.{u} ⥤ SmallSimplicialCategory.{u}`, and in
`topologicalCoherentRealizationAdjunction` it is
`topologicalCoherentRealization : SSet.{u} ⥤ TopologicalCategory.{u, u}`. The topological nerve
alone accepts every `TopologicalCategory.{u, v}`, but the counit, and with it every statement
below, exists only when objects and hom simplices or points lie in one universe `u`.

As a consequence, final and initial objects (Definition 1.2.12.1 and Remark 1.2.12.6) do not
change when one passes from a locally Kan simplicial category to its coherent nerve, or from a
topological category to its topological nerve. Together with
`HigherToposTheory.Chapter2.HFinalInvariance` this proves the passage between models in
[HTT Remark 1.2.12.2, printed p. 45](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63)
at the common-universe scope.

## Main statements

* `coherentNerveCounit_geometricWeakEquivalence`: Theorem 2.2.0.1.
* `coherentNerveCounit_isGeometricEquivalence`: the counit C[N(C)] ⟶ C is an equivalence of
  simplicial categories (Definition 1.1.4.4).
* `topologicalCoherentRealizationCounit_weakEquivalence`: Theorem 1.1.5.13.
* `topologicalCoherentRealizationCounit_isGeometricEquivalence`: the counit |C[N(C)]| ⟶ C is an
  equivalence in the sense of Definition 1.1.3.6.
* `isHFinal_iff_isHFinal_coherentNerve`, `isHInitial_iff_isHInitial_coherentNerve`,
  `TopologicalCategory.isHFinal_iff_isHFinal_topologicalNerve` and
  `TopologicalCategory.isHInitial_iff_isHInitial_topologicalNerve`: the passage to the nerve
  preserves and reflects final and initial objects.
-/

public section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "vertexOf" =>
  vertex coherentRealization
    (coherentRealizationObjectsIso :
      coherentRealization ⋙ RightMappingComparison.objects ≅ RightMappingComparison.vertices)

/-! ### Simplicial categories -/

section Simplicial

variable (C : SmallSimplicialCategory.{u}) [hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex]

/-- The counit on the hom object between two vertices of the coherent nerve. -/
private theorem coherentNerveCounit_geometricWeakEquivalence_vertex
    (x y : (simplicialNerveFunctor.obj C) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      ((coherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)) := by
  have : (simplicialNerveFunctor.obj C).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} C) _ _ hC
  exact (coherentNerveCounit_geometricWeakEquivalence_iff_rightMappingComparison x y).2
    (simplicialGeometricWeakEquivalences_rightMappingComparison x y)

/-- **HTT Theorem 2.2.0.1.** Let `C` be a simplicial category whose hom objects are Kan
complexes, and let `X` and `Y` be objects of `C`. The counit of the coherent nerve adjunction
maps the hom object of C[N(C)] between the vertices of `X` and `Y` to the hom object of `C`
between `X` and `Y` by a weak homotopy equivalence. -/
theorem coherentNerveCounit_geometricWeakEquivalence (X Y : C) :
    simplicialGeometricWeakEquivalences ((coherentRealizationAdjunction.counit.app C).map
      (vertexOf ((coherentNerveVertexEquiv C).symm X))
      (vertexOf ((coherentNerveVertexEquiv C).symm Y))) :=
  coherentNerveCounit_geometricWeakEquivalence_vertex C _ _

/-- For a simplicial category whose hom objects are Kan complexes, the counit
C[N(C)] ⟶ C is an equivalence of simplicial categories in the sense of HTT Definition 1.1.4.4. -/
theorem coherentNerveCounit_isGeometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationAdjunction.counit.app C) := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory]
  refine ⟨fun a b ↦ ?_, ⟨fun c ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective _ a
    obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective _ b
    exact Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences _
      (coherentNerveCounit_geometricWeakEquivalence_vertex C x y)
  · obtain ⟨x, hx⟩ := (coherentNerveVertexEquiv C).surjective c
    refine ⟨SimplicialComponents.of.{u} (vertexOf x), ⟨eqToIso ?_⟩⟩
    rw [← hx, coherentNerveVertexEquiv_apply]
    rfl

omit hC in
/-- The object of C[N(C)] given by an object of `C` is carried back to it by the counit. -/
private theorem coherentNerveCounit_obj_vertexOf (X : C) :
    (coherentRealizationAdjunction.counit.app C).obj
      (vertexOf ((coherentNerveVertexEquiv C).symm X)) = X := by
  rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply]

/-- **HTT Remark 1.2.12.2**, from a simplicial category to its coherent nerve: when the hom
objects of `C` are Kan complexes, an object of `C` is final exactly when its vertex is final
in the coherent nerve N(C). -/
theorem isHFinal_iff_isHFinal_coherentNerve (X : C) :
    IsHFinal X ↔ SimplicialMap.IsHFinal ((coherentNerveVertexEquiv C).symm X) := by
  have h := isHFinal_iff_of_isGeometricEquivalence (coherentNerveCounit_isGeometricEquivalence C)
    (vertexOf ((coherentNerveVertexEquiv C).symm X))
  rw [coherentNerveCounit_obj_vertexOf] at h
  exact h

/-- When the hom objects of `C` are Kan complexes, an object of `C` is initial exactly when its
vertex is initial in the coherent nerve N(C). -/
theorem isHInitial_iff_isHInitial_coherentNerve (X : C) :
    IsHInitial X ↔ SimplicialMap.IsHInitial ((coherentNerveVertexEquiv C).symm X) := by
  have h := isHInitial_iff_of_isGeometricEquivalence (coherentNerveCounit_isGeometricEquivalence C)
    (vertexOf ((coherentNerveVertexEquiv C).symm X))
  rw [coherentNerveCounit_obj_vertexOf] at h
  exact h

end Simplicial

/-! ### Topological categories -/

section Topological

variable (C : TopologicalCategory.{u, u})

/-- **HTT Theorem 1.1.5.13.** For a topological category `C` and objects `X` and `Y` of `C`, the
counit of the topological nerve adjunction maps the realized hom object of C[N(C)] between the
vertices of `X` and `Y` to the hom space of `C` between `X` and `Y` by a weak homotopy
equivalence. -/
theorem topologicalCoherentRealizationCounit_weakEquivalence (X Y : C) :
    cgWeakEquivalences ((topologicalCoherentRealizationAdjunction.counit.app C).map
      (vertexOf ((topologicalNerveVertexEquiv C).symm X))
      (vertexOf ((topologicalNerveVertexEquiv C).symm Y))) := by
  have := topologicalNerve_quasicategory C
  exact (topologicalCoherentRealizationCounit_weakEquivalence_iff_rightMappingComparison C X Y).2
    (simplicialGeometricWeakEquivalences_rightMappingComparison _ _)

/-- The paragraph after HTT Remark 1.1.5.17: for a topological category `C` the counit
|C[N(C)]| ⟶ C is an equivalence in the sense of HTT Definition 1.1.3.6. -/
theorem topologicalCoherentRealizationCounit_isGeometricEquivalence :
    EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (topologicalCoherentRealizationAdjunction.counit.app C)) := by
  rw [TopologicalCategory.isGeometricEquivalence_iff, TopologicalCategory.isFullyFaithful_iff]
  refine ⟨fun a b ↦ ?_, ⟨fun c ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective _ a
    obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective _ b
    obtain ⟨X, rfl⟩ := (topologicalNerveVertexEquiv C).symm.surjective x
    obtain ⟨Y, rfl⟩ := (topologicalNerveVertexEquiv C).symm.surjective y
    exact Localization.inverts toGeometricHomotopyCategory cgWeakEquivalences _
      (topologicalCoherentRealizationCounit_weakEquivalence C X Y)
  · let x := (topologicalNerveVertexEquiv C).symm c
    refine ⟨TopologicalCategory.toHo (vertexOf x), ⟨eqToIso ?_⟩⟩
    exact congrArg TopologicalCategory.toHo
      ((topologicalCoherentRealizationCounit_obj C x).trans (Equiv.apply_symm_apply _ c))

namespace TopologicalCategory

/-- **HTT Remark 1.2.12.2**, from a topological category to its topological nerve: an object of
`C` is final exactly when its vertex is final in the topological nerve N(C). -/
theorem isHFinal_iff_isHFinal_topologicalNerve (X : C) :
    IsHFinal X ↔ SimplicialMap.IsHFinal ((topologicalNerveVertexEquiv C).symm X) := by
  have h := isHFinal_iff_of_isGeometricEquivalence
    (topologicalCoherentRealizationCounit_isGeometricEquivalence C)
    (vertexOf ((topologicalNerveVertexEquiv C).symm X))
  rw [topologicalCoherentRealizationCounit_obj, Equiv.apply_symm_apply] at h
  exact h.trans (SimplicialMap.isHFinal_iff_topological _).symm

/-- An object of `C` is initial exactly when its vertex is initial in the topological nerve
N(C). -/
theorem isHInitial_iff_isHInitial_topologicalNerve (X : C) :
    IsHInitial X ↔ SimplicialMap.IsHInitial ((topologicalNerveVertexEquiv C).symm X) := by
  have h := isHInitial_iff_of_isGeometricEquivalence
    (topologicalCoherentRealizationCounit_isGeometricEquivalence C)
    (vertexOf ((topologicalNerveVertexEquiv C).symm X))
  rw [topologicalCoherentRealizationCounit_obj, Equiv.apply_symm_apply] at h
  exact h.trans (SimplicialMap.isHInitial_iff_topological _).symm

end TopologicalCategory

end Topological

end

end HigherToposTheory
