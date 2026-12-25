module

public import HigherToposTheory.Chapter1.TopologicalIntervalResolution
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence

/-!
# Topological functors representing ∞-categorical functors

[HTT Remark 1.2.7.1, printed p. 39](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57)
(April 9, 2017) says that for a cofibrant topological category C, for example C = |C[S]| for a
simplicial set S, the topological functors C ⟶ C' contain representatives for every
∞-categorical functor from C to C'. The other assertions of the remark are formalized in
`HigherToposTheory.Chapter1.TopologicalIntervalResolution` and
`HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy`.

We read an ∞-categorical functor from C to C' as a map of simplicial sets
N(C) ⟶ N(C') of topological nerves (Definition 1.1.5.5). A topological functor F represents
g when N(F) and g are homotopic, that is, equivalent as objects of the ∞-category
Fun(N(C), N(C')) (`AreHomotopic`, HTT §2.2.5). `TopologicalCategory.RepresentsFunctors C` says
that every map N(C) ⟶ N(C') into the nerve of every topological category C' is represented.

## Main statements

* `TopologicalCategory.representsFunctors_topologicalCoherentRealization`: the printed example.
  For every simplicial set S, the topological category |C[S]| represents all functors. The
  representing functor of g is the adjunct of the restriction of g along the unit
  S ⟶ N|C[S]|. The unit is a categorical equivalence (the paragraph after Remark 1.1.5.17,
  `topologicalCoherentRealizationUnit_isCategoricalEquivalence`), so precomposition with it
  reflects homotopy of maps into the quasicategory N(C') (Corollary 1.1.5.12 and
  Proposition 2.2.5.8).
* `TopologicalCategory.RepresentsFunctors.of_retract`: representation passes to retracts.
* `TopologicalCategory.representsFunctors_of_cofibrant`: the cofibrancy step. Cofibrancy is the
  left lifting property of the map from the empty topological category against the right
  lifting class of the generating cofibrations of `TopologicalCategory.{0, 0}`, as in
  `TopologicalIntervalResolution`. A cofibrant C is a retract of the source of every such
  trivial fibration P ⟶ C, so C represents all functors as soon as one such P does.

## Scope

The general cofibrant clause is not proved. The missing input is a trivial fibration P ⟶ C
from some P that represents all functors, for example a cofibrant replacement by a cell
complex together with representation for cell complexes. Both come from a model structure on
topological categories that is Quillen equivalent to the Joyal model structure, which the Book
does not have. The cofibrancy notion of `TopologicalIntervalResolution` is stated in
`TopologicalCategory.{0, 0}`. The other statements hold in `TopologicalCategory.{u, u}`, the
scope of `topologicalCoherentRealizationAdjunction`.
-/

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory

noncomputable section

/-- Precomposition with a categorical equivalence reflects homotopy of maps into an
∞-category. -/
theorem SimplicialMap.IsCategoricalEquivalence.areHomotopic_of_comp {K L C : SSet.{u}}
    [C.Quasicategory] {w : K ⟶ L} (hw : IsCategoricalEquivalence w) {f g : L ⟶ C}
    (h : AreHomotopic (w ≫ f) (w ≫ g)) : AreHomotopic f g := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  apply (hw.categoricalEquivalences C).injective
  rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass]
  exact h

namespace TopologicalCategory

/-- A topological category `C` represents all ∞-categorical functors (HTT Remark 1.2.7.1) if
for every topological category `D`, every map of topological nerves N(C) ⟶ N(D) is homotopic,
as an object of Fun(N(C), N(D)), to the nerve of a topological functor C ⟶ D. -/
@[expose]
def RepresentsFunctors (C : TopologicalCategory.{u, u}) : Prop :=
  ∀ (D : TopologicalCategory.{u, u})
    (g : topologicalNerveFunctor.obj C ⟶ topologicalNerveFunctor.obj D),
    ∃ F : C ⟶ D, AreHomotopic (topologicalNerveFunctor.map F) g

/-- **HTT Remark 1.2.7.1**, the example C = |C[S]|. For every simplicial set `S` and every
topological category `D`, every map N|C[S]| ⟶ N(D) of topological nerves is homotopic to the
nerve of a topological functor |C[S]| ⟶ D. -/
theorem representsFunctors_topologicalCoherentRealization (S : SSet.{u}) :
    RepresentsFunctors (topologicalCoherentRealization.obj S) := by
  intro D g
  let adj := topologicalCoherentRealizationAdjunction.{u}
  let η : S ⟶ topologicalNerveFunctor.obj (topologicalCoherentRealization.obj S) := adj.unit.app S
  let F := (adj.homEquiv S D).symm (η ≫ g)
  have hq : (topologicalNerveFunctor.obj D).Quasicategory := topologicalNerve_quasicategory D
  refine ⟨F,
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence S).areHomotopic_of_comp ?_⟩
  have hF : η ≫ topologicalNerveFunctor.map F = η ≫ g := by
    rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  rw [hF]
  exact AreHomotopic.refl _

/-- A retract of a topological category that represents all functors represents all
functors. -/
theorem RepresentsFunctors.of_retract {C P : TopologicalCategory.{u, u}}
    (hP : RepresentsFunctors P) (s : C ⟶ P) (p : P ⟶ C) (hsp : s ≫ p = 𝟙 C) :
    RepresentsFunctors C := by
  intro D g
  obtain ⟨G, hG⟩ := hP D (topologicalNerveFunctor.map p ≫ g)
  refine ⟨s ≫ G, ?_⟩
  have h := hG.comp_left (topologicalNerveFunctor.map s)
  have e : topologicalNerveFunctor.map s ≫ topologicalNerveFunctor.map p ≫ g = g := by
    rw [← Category.assoc, ← Functor.map_comp, hsp, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [e] at h
  rw [Functor.map_comp]
  exact h

open IntervalResolution in
/-- **HTT Remark 1.2.7.1**, the cofibrancy step. Let `C` be a cofibrant topological category:
the functor from the empty topological category has the left lifting property against every
functor in the right lifting class of the generating cofibrations of `TopologicalCategory.{0, 0}`.
If `p : P ⟶ C` is such a trivial fibration and `P` represents all functors, then so does `C`. -/
theorem representsFunctors_of_cofibrant {C P : TopologicalCategory.{0, 0}}
    (hC : ∀ {X Y : TopologicalCategory.{0, 0}} (F : X ⟶ Y),
      topologicalCofibrationGenerators.rlp F → HasLiftingProperty (emptyCategoryIsInitial.to C) F)
    (p : P ⟶ C) (hp : topologicalCofibrationGenerators.rlp p) (hP : RepresentsFunctors P) :
    RepresentsFunctors C := by
  rw [← quillenTrivialFibrations_eq_rlp] at hp
  have hC' : ObjectLLP quillenTrivialFibrations C := by
    rw [objectLLP_iff_initial emptyCategoryIsInitial, quillenTrivialFibrations_eq_rlp]
    exact hC
  obtain ⟨s, hs⟩ := hC' p hp (𝟙 C)
  exact hP.of_retract s p hs

end TopologicalCategory

end

end HigherToposTheory
