import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter1.TopologicalCategoryUniverseLift
import HigherToposTheory.Chapter2.InitialFinalObjects

/-! Witnesses for `HigherToposTheory.Chapter1.CofibrantFunctorRepresentation` and
`HigherToposTheory.Chapter1.TopologicalMappingPathCategory` (HTT Remark 1.2.7.1).

(a) The simplicial set S in the example C = |C[S]| need not be an ∞-category: the inner horn
Λ[2, 1] is not a quasicategory, yet |C[Λ[2, 1]]| is cofibrant in every universe (and in the
generator form in `TopologicalCategory.{0, 0}`), and every map from N|C[Λ[2, 1]]|
to the nerve of any topological category is homotopic to the nerve of a topological functor.
Representation for |C[S]| also follows from the general cofibrant clause.

(b) The retract hypothesis is met by every isomorphism of topological categories, so
representation of all functors is invariant under isomorphism.

(c) The walking arrow [1] is cofibrant by `quillen_hasLiftingProperty_obstruction`, so it
represents all functors.

(d) The mapping-path factorization of the projection from the interval resolution onto the
commuting square [1] × [1]: the end-point functor is a trivial fibration, although the projection
itself has no section (`noSection`).

(e) The universe lift `universeLift` of `HigherToposTheory.Chapter1.TopologicalCategoryUniverseLift`.
The lift of the interval-resolution projection to any larger universe is still a weak equivalence,
and its nerve a categorical equivalence. The lift of the walking arrow represents all functors
into topological categories of the larger universe once the lift of |C[N[1]]| does. -/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open HigherToposTheory.TopologicalCategory.IntervalResolution
open scoped Simplicial

universe u

namespace CofibrantFunctorRepresentationExamples

/-! (a) A source that is not an ∞-category. -/

example : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory ∧
    RepresentsFunctors (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{u})) :=
  ⟨not_quasicategory_horn_two_one, representsFunctors_topologicalCoherentRealization _⟩

example : IsCofibrantObject (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{u})) :=
  topologicalCoherentRealization_cofibrant _

example {X Y : TopologicalCategory.{0, 0}} (F : X ⟶ Y)
    (hF : topologicalCofibrationGenerators.rlp F) :
    HasLiftingProperty
      (emptyCategoryIsInitial.to (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{0}))) F :=
  (isCofibrantObject_iff_generators _).1 (topologicalCoherentRealization_cofibrant _) F hF

example (S : SSet.{u}) : RepresentsFunctors (topologicalCoherentRealization.obj S) :=
  representsFunctors_of_cofibrant (topologicalCoherentRealization_cofibrant S)

/-! (b) Invariance under isomorphism. -/

example {C P : TopologicalCategory.{u, u}} (e : C ≅ P) (hP : RepresentsFunctors P) :
    RepresentsFunctors C :=
  hP.of_retract e.hom e.inv e.hom_inv_id

/-! (c) The walking arrow is cofibrant, so it represents all functors. -/

example : RepresentsFunctors walkingArrow :=
  representsFunctors_of_cofibrant
    ((isCofibrantObject_iff_generators _).2 quillen_hasLiftingProperty_obstruction.1)

/-! (d) The mapping-path factorization of a projection without a section. -/

example : quillenTrivialFibrations (pathEnd projection) ∧
    pathIncl projection ≫ pathEnd projection = projection ∧
    ∀ F : commutingSquare ⟶ intervalResolution, F ≫ projection ≠ 𝟙 _ :=
  ⟨pathEnd_mem_topologicalTrivialFibrations projection projection_objHomOnto.1
      ((isGeometricEquivalence_iff_weakHomotopyEquivalence projection).1
        projection_isGeometricEquivalence).1,
    pathIncl_comp_pathEnd projection, fun F h ↦ noSection F h⟩

/-! (e) The universe lift. -/

universe v

example : IsGeometricEquivalence (universeLift.{0, v}.map projection) :=
  universeLift_map_isGeometricEquivalence projection
    ((isGeometricEquivalence_iff_weakHomotopyEquivalence projection).1
      projection_isGeometricEquivalence).1 projection_objHomOnto.1

example : SimplicialMap.IsCategoricalEquivalence
    (topologicalNerveFunctor.map (universeLift.{0, v}.map projection)) :=
  (isGeometricEquivalence_iff_topologicalNerve _).1
    (universeLift_map_isGeometricEquivalence projection
      ((isGeometricEquivalence_iff_weakHomotopyEquivalence projection).1
        projection_isGeometricEquivalence).1 projection_objHomOnto.1)

noncomputable example (x y : walkingArrow) :
    homSpace (C := universeLift.{0, v}.obj walkingArrow) (universeLiftObjEquiv _ x)
      (universeLiftObjEquiv _ y) ≃ₜ homSpace x y :=
  universeLiftHomHomeomorph _ x y

example (hA : RepresentsFunctors (universeLift.{0, v}.obj
      (topologicalCoherentRealization.obj (topologicalNerveFunctor.obj walkingArrow)))) :
    RepresentsFunctors (universeLift.{0, v}.obj walkingArrow) :=
  representsFunctors_universeLift_of_cofibrant
    ((isCofibrantObject_iff_generators _).2 quillen_hasLiftingProperty_obstruction.1) hA

end CofibrantFunctorRepresentationExamples
