module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

import HigherToposTheory.Chapter3.MarkedOppositeFamily

/-!
# Opposite correspondences over the interval

In the proof of [HTT Proposition 5.2.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=361)
(April 9, 2017, printed pp. 343–344, PDF pp. 361–362), the mapping-space test
for a coCartesian edge can be applied to its opposite as a Cartesian edge.
After identifying the opposite interval with the standard interval, the
opposite of an edge over the forward edge is again over the forward edge.
The opposite of the strict fiber at `i` is the strict fiber of the reversed
projection at `i.rev`, with the same map to the opposite total space.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (innerFibrations_iff_op_innerFibrations
  opEdgeMap opEdgeMap_comp opEdgeMap_endpoint opVertexMap)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The opposite projection with its base identified with the standard interval. -/
@[expose]
def oppositeIntervalProjection {X : SSet.{u}} (p : X ⟶ Δ[1]) : X.op ⟶ Δ[1] :=
  SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋1⦌).hom

/-- Reversing the interval projection preserves and reflects the inner-fibration condition. -/
theorem innerFibration_oppositeIntervalProjection_iff {X : SSet.{u}} (p : X ⟶ Δ[1]) :
    InnerFibration (oppositeIntervalProjection p) ↔ InnerFibration p := by
  rw [innerFibration_iff, innerFibration_iff, innerFibrations_iff_op_innerFibrations p]
  exact (innerFibrations.arrow_mk_iso_iff
    (Arrow.isoMk' (SSet.opFunctor.map p) (oppositeIntervalProjection p)
      (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (by rw [oppositeIntervalProjection, Iso.refl_hom,
        Category.id_comp]))).symm

instance {X : SSet.{u}} (p : X ⟶ Δ[1]) [InnerFibration p] :
    InnerFibration (oppositeIntervalProjection p) :=
  (innerFibration_oppositeIntervalProjection_iff p).2 inferInstance

/-- The actual opposite of a represented edge over the forward edge is over the
forward edge for the reversed interval projection. -/
theorem opEdgeMap_comp_oppositeIntervalProjection {X : SSet.{u}} (p : X ⟶ Δ[1])
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : e ≫ p = 𝟙 _) :
    opEdgeMap e ≫ oppositeIntervalProjection p = 𝟙 _ := by
  rw [oppositeIntervalProjection, ← Category.assoc, ← opEdgeMap_comp, he,
    opEdgeMap, SSet.opFunctor.map_id, Category.comp_id, Iso.inv_hom_id]

/-- In the reversed interval projection, the actual opposite of a coCartesian
edge is Cartesian, and conversely. -/
theorem isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection {X : SSet.{u}}
    (p : X ⟶ Δ[1]) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔ IsCartesianEdge (oppositeIntervalProjection p) (opEdgeMap e) := by
  let j := stdSimplex.opIso.{u} ⦋1⦌
  change IsCartesianEdge (SSet.opFunctor.map p) (opEdgeMap e) ↔
    IsCartesianEdge (SSet.opFunctor.map p ≫ j.hom) (opEdgeMap e)
  refine ⟨fun h ↦ isCartesianEdge_comp _ j.hom _ h (isCartesianEdge_of_isIso _ _), fun h ↦ ?_⟩
  have h' := isCartesianEdge_comp (SSet.opFunctor.map p ≫ j.hom) j.inv (opEdgeMap e) h
    (isCartesianEdge_of_isIso _ _)
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'

private theorem yonedaEquiv_opVertexMap {X : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (opVertexMap x) = SSet.opObjEquiv.symm (SSet.yonedaEquiv x) := by
  rw [opVertexMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map]
  have h : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋0⦌).inv) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  rw [h, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The opposite edge with its endpoints exhibited as the opposite vertices
of the target and source of the given edge. -/
def oppositeIntervalEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    SSet.Edge (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
  let f := SSet.yonedaEquiv.symm e.edge
  SSet.Edge.mk (SSet.yonedaEquiv (opEdgeMap f)) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, opEdgeMap_endpoint,
      show (1 : Fin 2).rev = 0 from rfl, e.δ_zero_yonedaEquiv_symm, yonedaEquiv_opVertexMap,
      Equiv.apply_symm_apply]) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, opEdgeMap_endpoint,
      show (0 : Fin 2).rev = 1 from rfl, e.δ_one_yonedaEquiv_symm, yonedaEquiv_opVertexMap,
      Equiv.apply_symm_apply])

/-- The typed opposite edge is represented by the shared opposite edge map. -/
@[simp]
theorem yonedaEquiv_symm_oppositeIntervalEdge_edge {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : SSet.Edge x y) :
    SSet.yonedaEquiv.symm (oppositeIntervalEdge e).edge = opEdgeMap (SSet.yonedaEquiv.symm e.edge) :=
  SSet.yonedaEquiv.symm_apply_apply _

/-- A typed edge over the forward edge reverses to a typed edge over the forward edge. -/
theorem oppositeIntervalEdge_over_forward {X : SSet.{u}} (p : X ⟶ Δ[1]) {x y : X _⦋0⦌}
    (e : SSet.Edge x y) (he : SSet.yonedaEquiv.symm e.edge ≫ p = 𝟙 _) :
    SSet.yonedaEquiv.symm (oppositeIntervalEdge e).edge ≫ oppositeIntervalProjection p = 𝟙 _ := by
  rw [yonedaEquiv_symm_oppositeIntervalEdge_edge]
  exact opEdgeMap_comp_oppositeIntervalProjection p _ he

/-- The typed opposite edge is Cartesian for the reversed projection exactly when
the original edge is coCartesian. -/
theorem isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalEdge {X : SSet.{u}}
    (p : X ⟶ Δ[1]) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      IsCartesianEdge (oppositeIntervalProjection p)
        (SSet.yonedaEquiv.symm (oppositeIntervalEdge e).edge) := by
  rw [yonedaEquiv_symm_oppositeIntervalEdge_edge]
  exact isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection p _

/-- The value at an opposite vertex is the reversed value at the original vertex. -/
@[simp]
theorem oppositeIntervalProjection_vertex {X : SSet.{u}} (p : X ⟶ Δ[1]) (x : X _⦋0⦌) :
    stdSimplex.obj₀Equiv ((oppositeIntervalProjection p).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) =
      (stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x)).rev := by
  change ((stdSimplex.opIso ⦋1⦌).hom.app (op ⦋0⦌)
    ((SSet.opFunctor.map p).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))) 0 = _
  rw [stdSimplex.opIso_hom_app_hom_apply, stdSimplex.opObjEquiv_apply,
    SSet.opFunctor_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- A vertex lies over `i` if and only if its opposite lies over `i.rev`. -/
theorem oppositeIntervalProjection_vertex_eq_iff {X : SSet.{u}} (p : X ⟶ Δ[1]) (x : X _⦋0⦌)
    (i : Fin 2) :
    (oppositeIntervalProjection p).app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
        stdSimplex.obj₀Equiv.symm i.rev ↔
      p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm i := by
  rw [← stdSimplex.obj₀Equiv.apply_eq_iff_eq (x := (oppositeIntervalProjection p).app _ _),
    Equiv.apply_symm_apply, oppositeIntervalProjection_vertex, Fin.rev_inj]
  exact stdSimplex.obj₀Equiv.eq_symm_apply.symm

private theorem intervalVertex_eq_delta (i : Fin 2) :
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.δ i.rev := by
  fin_cases i
  · exact stdSimplex.δ_one_eq_const.symm
  · exact stdSimplex.δ_zero_eq_const.symm

private theorem isPullback_oppositeCorrespondenceFiber {X : SSet.{u}} (p : X ⟶ Δ[1]) (i : Fin 2) :
    IsPullback (SSet.opFunctor.map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i))))
      (SSet.opFunctor.map (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫
        (stdSimplex.opIso ⦋0⦌).hom)
      (oppositeIntervalProjection p) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) := by
  rw [intervalVertex_eq_delta i, intervalVertex_eq_delta i.rev, Fin.rev_rev]
  have h := isPullback_oppositeSimplexPullback p (SimplexCategory.δ i.rev)
  rw [SimplexCategory.rev_map_δ, Fin.rev_rev] at h
  exact h

/-- The opposite of the literal strict fiber at `i` is the literal strict
fiber of the reversed projection at `i.rev`. -/
def oppositeCorrespondenceFiberIso {X : SSet.{u}} (p : X ⟶ Δ[1]) (i : Fin 2) :
    (correspondenceFiber p i).op ≅ correspondenceFiber (oppositeIntervalProjection p) i.rev :=
  (isPullback_oppositeCorrespondenceFiber p i).isoPullback

/-- The comparison of opposite fibers commutes with the inclusions into the opposite total space. -/
@[reassoc (attr := simp)]
theorem oppositeCorrespondenceFiberIso_hom_fst {X : SSet.{u}} (p : X ⟶ Δ[1]) (i : Fin 2) :
    (oppositeCorrespondenceFiberIso p i).hom ≫ pullback.fst (oppositeIntervalProjection p)
      (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ Δ[1]) =
    SSet.opFunctor.map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1])) :=
  (isPullback_oppositeCorrespondenceFiber p i).isoPullback_hom_fst

/-- The fiber comparison takes the opposite of a fiber vertex to a vertex with
the opposite image in the total space. -/
@[simp]
theorem oppositeCorrespondenceFiberIso_hom_fst_vertex {X : SSet.{u}} (p : X ⟶ Δ[1]) (i : Fin 2)
    (v : (correspondenceFiber p i) _⦋0⦌) :
    (pullback.fst (oppositeIntervalProjection p)
      (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ Δ[1])).app (op ⦋0⦌)
        ((oppositeCorrespondenceFiberIso p i).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)) =
      SSet.opObjEquiv.symm ((pullback.fst p
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1])).app (op ⦋0⦌) v) := by
  change ((oppositeCorrespondenceFiberIso p i).hom ≫ pullback.fst (oppositeIntervalProjection p)
    (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ Δ[1])).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm v) = _
  rw [oppositeCorrespondenceFiberIso_hom_fst, SSet.opFunctor_map, Equiv.apply_symm_apply]

/-- A vertex of the opposite total space over zero is the opposite image of a
vertex of the original strict fiber over one. -/
theorem exists_correspondenceFiber_one_vertex_of_oppositeIntervalProjection_zero
    {X : SSet.{u}} (p : X ⟶ Δ[1]) {x : X.op _⦋0⦌}
    (hx : (oppositeIntervalProjection p).app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0) :
    ∃ v : (correspondenceFiber p 1) _⦋0⦌,
      SSet.opObjEquiv.symm ((pullback.fst p
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1])).app (op ⦋0⦌) v) = x := by
  have hx' := (oppositeIntervalProjection_vertex_eq_iff p (SSet.opObjEquiv x) 1).1
    (by simpa only [Equiv.symm_apply_apply, show (1 : Fin 2).rev = 0 from rfl] using hx)
  exact ⟨strictFiberVertex p (SSet.opObjEquiv x) hx', by
    rw [strictFiberVertex_fst p (SSet.opObjEquiv x) hx', Equiv.symm_apply_apply]⟩

end

end HigherToposTheory
