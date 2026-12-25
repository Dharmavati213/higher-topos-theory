module

public import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
public import HigherToposTheory.Chapter4.TopologicalNerveUniverse
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import all HigherToposTheory.Chapter4.TopologicalNerveUniverse

/-!
# Universe lift of topological categories

[HTT Remark 1.2.7.1, printed p. 39](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57)
puts no size condition on the target C' of a topological functor C ⟶ C'. In
`HigherToposTheory.Chapter1.CofibrantFunctorRepresentation` the remark is proved for C and C' in a
common universe. Here we lift a topological category to a larger universe, to compare a small
cofibrant C with large targets.

`TopologicalCategory.universeLift : TopologicalCategory.{u, u} ⥤ TopologicalCategory.{max u v, max u v}`
replaces the objects by `ULift` and every hom space by its `ULift`, with the same topology
(`universeLiftHomHomeomorph`). A topological functor L C ⟶ D into a topological category D in the
larger universe is a topological functor from C to D: an object map and continuous hom maps
compatible with identities and composition.

## Main statements

* `TopologicalCategory.universeLift_map_isGeometricEquivalence`: the lift of a functor that is
  surjective on objects and a weak homotopy equivalence on every hom space is a weak equivalence of
  topological categories (HTT Definition 1.1.3.6).
* `TopologicalCategory.representsFunctors_universeLift_of_cofibrant_of_isGeometricEquivalence`:
  let C be cofibrant in `u` and let ε : A ⟶ C be a weak equivalence that is surjective on objects.
  If the lift of A represents all functors into topological categories of universe `max u v`, so
  does the lift of C. The proof transports the retraction of the mapping-path category P(ε) onto C
  and the constant-path inclusion A ⟶ P(ε) along the lift.
* `TopologicalCategory.representsFunctors_universeLift_of_cofibrant`: the case A = |C[N(C)]|, with
  ε the counit.
* `TopologicalCategory.representsFunctors_universeLift_of_cofibrant_of_iso`: if moreover the lift
  of |C[N(C)]| is isomorphic to the realization |C[T]| of a simplicial set T in universe
  `max u v`, then the lift of C represents all functors into topological categories of universe
  `max u v`.

## What is not proved here

For the large-target clause of the remark it remains to identify the lift of |C[S]| with
|C[ULift S]| for a simplicial set S in universe `u`. This needs the universe compatibility of
coherent realization C[−] (a left Kan extension) and of CG geometric realization as a monoidal
functor.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.TopologicalCategory

noncomputable section

/-- The universe lift of a topological category on objects: objects and hom spaces are lifted to
`ULift`, with the original topology on hom spaces. -/
def universeLiftObj (C : TopologicalCategory.{u, u}) : TopologicalCategory.{max u v, max u v} :=
  liftObjEnrichment (liftHomEnrichment.{u, v, u} C)

/-- The universe lift of a topological functor: the same object map and hom maps, conjugated by
`ULift`. -/
def universeLiftMap {C D : TopologicalCategory.{u, u}} (F : C ⟶ D) :
    universeLiftObj.{u, v} C ⟶ universeLiftObj.{u, v} D where
  obj x := ULift.up (F.obj x.down)
  map x y := cgLift.{u, v}.map (F.map x.down y.down)
  map_id x := (enrichedFunctorTransport cgLift.{u, v} F).map_id x.down
  map_comp x y z := (enrichedFunctorTransport cgLift.{u, v} F).map_comp x.down y.down z.down

/-- The universe lift of topological categories, from universe `u` to universe `max u v`.
Objects and hom spaces are lifted to `ULift`, with the original topology on hom spaces. -/
def universeLift : TopologicalCategory.{u, u} ⥤ TopologicalCategory.{max u v, max u v} where
  obj C := universeLiftObj.{u, v} C
  map F := universeLiftMap.{u, v} F
  map_id _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦
    (Category.comp_id _).trans (cgLift.{u, v}.map_id _))
  map_comp _ _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦
    (Category.comp_id _).trans (cgLift.{u, v}.map_comp _ _))

/-- The objects of the universe lift are the lifts of the original objects. -/
def universeLiftObjEquiv (C : TopologicalCategory.{u, u}) : C ≃ universeLift.{u, v}.obj C :=
  Equiv.ulift.symm

/-- The hom space between two lifted objects is homeomorphic to the original hom space. -/
def universeLiftHomHomeomorph (C : TopologicalCategory.{u, u}) (x y : C) :
    homSpace (C := universeLift.{u, v}.obj C) (universeLiftObjEquiv C x)
      (universeLiftObjEquiv C y) ≃ₜ homSpace x y :=
  Homeomorph.ulift

/-- The lift of a functor acts on lifted objects by the original object map. -/
theorem universeLift_map_obj {C D : TopologicalCategory.{u, u}} (F : C ⟶ D) (x : C) :
    (universeLift.{u, v}.map F).obj (universeLiftObjEquiv C x) =
      universeLiftObjEquiv D (F.obj x) := by
  rfl

/-- Let `F` be surjective on objects and a weak homotopy equivalence on every hom space. Then the
universe lift of `F` is a weak equivalence of topological categories (HTT Definition 1.1.3.6). -/
theorem universeLift_map_isGeometricEquivalence {C D : TopologicalCategory.{u, u}} (F : C ⟶ D)
    (hF : ∀ x y : C, IsWeakHomotopyEquivalence (cgContinuousMap (F.map x y)))
    (hobj : Function.Surjective F.obj) :
    IsGeometricEquivalence (universeLift.{u, v}.map F) := by
  rw [isGeometricEquivalence_iff_weakHomotopyEquivalence]
  refine ⟨fun x y ↦ ?_, fun d ↦ ?_⟩
  · let e₁ := universeLiftHomHomeomorph.{u, v} C x.down y.down
    let e₂ := universeLiftHomHomeomorph.{u, v} D (F.obj x.down) (F.obj y.down)
    have h : cgContinuousMap ((universeLift.{u, v}.map F).map x y) =
        (ContinuousMap.ofClass e₂.symm).comp
          ((cgContinuousMap (F.map x.down y.down)).comp (ContinuousMap.ofClass e₁)) :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [h]
    exact (isWeakHomotopyEquivalence_homeomorph e₂.symm).comp
      ((hF x.down y.down).comp (isWeakHomotopyEquivalence_homeomorph e₁))
  · obtain ⟨x, hx⟩ := hobj d.down
    refine ⟨universeLiftObjEquiv C x, ⟨eqToIso ?_⟩⟩
    exact congrArg toHo ((universeLift_map_obj F x).trans (congrArg ULift.up hx))

/-- A topological category isomorphic to one that represents all functors represents all
functors. -/
theorem RepresentsFunctors.of_iso {C P : TopologicalCategory.{u, u}} (hP : RepresentsFunctors P)
    (e : C ≅ P) : RepresentsFunctors C :=
  hP.of_retract e.hom e.inv e.hom_inv_id

/-- Let `C` be cofibrant in universe `u` and let `ε : A ⟶ C` be a weak equivalence of topological
categories that is surjective on objects. If the universe lift of `A` represents all functors into
topological categories of universe `max u v`, then so does the universe lift of `C`.

The lift of the end-point functor of the mapping-path category P(ε) still has the lifted section,
and the lifted constant-path inclusion A ⟶ P(ε) is still a weak equivalence with a retraction. -/
theorem representsFunctors_universeLift_of_cofibrant_of_isGeometricEquivalence
    {A C : TopologicalCategory.{u, u}} (hC : IsCofibrantObject C)
    (ε : A ⟶ C) (hε : IsGeometricEquivalence ε) (hobj : Function.Surjective ε.obj)
    (hA : RepresentsFunctors (universeLift.{u, v}.obj A)) :
    RepresentsFunctors (universeLift.{u, v}.obj C) := by
  have hmap := ((isGeometricEquivalence_iff_weakHomotopyEquivalence ε).1 hε).1
  obtain ⟨s, hs⟩ := hC (pathEnd ε) (pathEnd_mem_topologicalTrivialFibrations ε hobj hmap) (𝟙 C)
  have hP : RepresentsFunctors (universeLift.{u, v}.obj (pathCategory ε)) :=
    hA.of_section (universeLift.map (pathIncl ε)) (universeLift.map (pathRetract ε))
      (by rw [← Functor.map_comp, pathIncl_comp_pathRetract, CategoryTheory.Functor.map_id])
      ((isGeometricEquivalence_iff_topologicalNerve _).1
        (universeLift_map_isGeometricEquivalence _ (pathInclMap_isWeakHomotopyEquivalence ε)
          (fun a ↦ ⟨a, rfl⟩)))
  exact hP.of_retract (universeLift.map s) (universeLift.map (pathEnd ε))
    (by rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id])

/-- Let `C` be cofibrant in universe `u`. If the universe lift of |C[N(C)]| represents all functors
into topological categories of universe `max u v`, then so does the universe lift of `C`. -/
theorem representsFunctors_universeLift_of_cofibrant {C : TopologicalCategory.{u, u}}
    (hC : IsCofibrantObject C)
    (hA : RepresentsFunctors (universeLift.{u, v}.obj
      (topologicalCoherentRealization.obj (topologicalNerveFunctor.obj C)))) :
    RepresentsFunctors (universeLift.{u, v}.obj C) :=
  representsFunctors_universeLift_of_cofibrant_of_isGeometricEquivalence hC
    (topologicalCoherentRealizationAdjunction.counit.app C)
    (topologicalCoherentRealizationCounit_isGeometricEquivalence C)
    (fun c ↦ ⟨_, (topologicalCoherentRealizationCounit_obj C
      ((topologicalNerveVertexEquiv C).symm c)).trans (Equiv.apply_symm_apply _ c)⟩)
    hA

/-- Let `C` be cofibrant in universe `u`, and suppose that the universe lift of |C[N(C)]| is
isomorphic to |C[T]| for a simplicial set `T` in universe `max u v`. Then for every topological
category `D` in universe `max u v`, every map of topological nerves from the lift of `C` to `D` is
homotopic to the nerve of a topological functor. -/
theorem representsFunctors_universeLift_of_cofibrant_of_iso {C : TopologicalCategory.{u, u}}
    (hC : IsCofibrantObject C) {T : SSet.{max u v}}
    (e : universeLift.{u, v}.obj
        (topologicalCoherentRealization.obj (topologicalNerveFunctor.obj C)) ≅
      topologicalCoherentRealization.obj T) :
    RepresentsFunctors (universeLift.{u, v}.obj C) :=
  representsFunctors_universeLift_of_cofibrant hC
    ((representsFunctors_topologicalCoherentRealization T).of_iso e)

end

end HigherToposTheory.TopologicalCategory
