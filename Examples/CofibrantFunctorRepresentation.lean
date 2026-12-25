import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter2.InitialFinalObjects

/-! Witnesses for `HigherToposTheory.Chapter1.CofibrantFunctorRepresentation`
(HTT Remark 1.2.7.1).

(a) The simplicial set S in the example C = |C[S]| need not be an ∞-category: the inner horn
Λ[2, 1] is not a quasicategory, yet every map from N|C[Λ[2, 1]]| to the nerve of any
topological category is homotopic to the nerve of a topological functor.

(b) The retract hypothesis is met by every isomorphism of topological categories, so
representation of all functors is invariant under isomorphism.

(c) The cofibrancy hypothesis of `representsFunctors_of_cofibrant` is met by the walking arrow
[1], which is cofibrant by `quillen_hasLiftingProperty_obstruction`. So [1] represents all
functors as soon as some trivial fibration onto it has a source that does. -/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open HigherToposTheory.TopologicalCategory.IntervalResolution
open scoped Simplicial

universe u

namespace CofibrantFunctorRepresentationExamples

/-! (a) A source that is not an ∞-category. -/

example : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory ∧
    RepresentsFunctors (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{u})) :=
  ⟨not_quasicategory_horn_two_one, representsFunctors_topologicalCoherentRealization _⟩

/-! (b) Invariance under isomorphism. -/

example {C P : TopologicalCategory.{u, u}} (e : C ≅ P) (hP : RepresentsFunctors P) :
    RepresentsFunctors C :=
  hP.of_retract e.hom e.inv e.hom_inv_id

/-! (c) The walking arrow meets the cofibrancy hypothesis. -/

example {P : TopologicalCategory.{0, 0}} (p : P ⟶ walkingArrow)
    (hp : topologicalCofibrationGenerators.rlp p) (hP : RepresentsFunctors P) :
    RepresentsFunctors walkingArrow :=
  representsFunctors_of_cofibrant quillen_hasLiftingProperty_obstruction.1 p hp hP

end CofibrantFunctorRepresentationExamples
