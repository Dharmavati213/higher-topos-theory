module

public import HigherToposTheory.Chapter1.LabeledSimplicialResolution
public import HigherToposTheory.Chapter1.RealizedStandardProducts
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter1.RealizedStandardProducts
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import Mathlib.Data.Finsupp.Order
import Mathlib.Geometry.Convex.ConvexSpace.Topology

/-!
# Positive label support on the realized labeled resolution

A realized point of the labeled resolution has a continuous distribution of
barycentric weights on its labels. The loci where a label has positive weight
form an open cover. This supplies the labels for approximation relative to a
based cube's boundary in the comparison behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Opposite SSet Convexity
open scoped Simplicial

universe u

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

private abbrev WeightSpace : TopCat.{u} := TopCat.of (ULift.{u} (StdSimplex ℝ ℕ))

private def simplexWeights {K : SSet.{u}} {m : SimplexCategoryᵒᵖ}
    (x : (functor.obj K).obj m) : C(StdSimplex ℝ (Fin (m.unop.len + 1)), WeightSpace.{u}) :=
  ⟨fun w => ULift.up (w.map x.1), Homeomorph.ulift.symm.continuous.comp (StdSimplex.continuous_map ℝ x.1)⟩

private def singularLabelWeights (K : SSet.{u}) : functor.obj K ⟶ TopCat.toSSet.obj WeightSpace.{u} where
  app m := ↾fun x => (TopCat.toSSetObjEquiv _ m).symm (simplexWeights x)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ n).injective
    apply ContinuousMap.ext
    intro w
    change TopCat.toSSetObjEquiv _ n ((TopCat.toSSetObjEquiv _ n).symm
      (simplexWeights ((functor.obj K).map f x))) w =
      TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.obj WeightSpace.{u}).map f
        ((TopCat.toSSetObjEquiv _ m).symm (simplexWeights x))) w
    have h := TopCat.toSSetObjEquiv_naturality_apply (X := WeightSpace.{u}) f.unop
      ((TopCat.toSSetObjEquiv _ m).symm (simplexWeights x)) w
    change TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.obj WeightSpace.{u}).map f
      ((TopCat.toSSetObjEquiv _ m).symm (simplexWeights x))) w = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [Equiv.apply_symm_apply, h]
    exact congrArg ULift.up (StdSimplex.map_comp w f.unop.toOrderHom x.1)

private def realizedWeightMap (K : SSet.{u}) : |functor.obj K| ⟶ WeightSpace.{u} :=
  (sSetTopAdj.homEquiv _ _).symm (singularLabelWeights K)

/-- Barycentric weights on the labels of an actual realized point. -/
def labelWeights (K : SSet.{u}) : C(|functor.obj K|, StdSimplex ℝ ℕ) :=
  (show C(WeightSpace.{u}, StdSimplex ℝ ℕ) from ⟨ULift.down, Homeomorph.ulift.continuous⟩).comp (realizedWeightMap K).hom

private theorem toTopHomeo_symm_apply {n : SimplexCategory}
    (w : StdSimplex ℝ (Fin (n.len + 1))) :
    n.toTopHomeo.{u}.symm w = toTopSimplex.inv.app n (.up w) := rfl

/-- On each characteristic simplex the actual label weights are the ordinary
barycentric weights summed over equal labels. -/
theorem labelWeights_realizationPoint {K : SSet.{u}} {n : ℕ} (x : (functor.obj K) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    labelWeights K (realizationPoint x w) = w.map x.1 := by
  have h : sSetTopAdj.homEquiv _ _ (realizedWeightMap K) = singularLabelWeights K :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  rw [Adjunction.homEquiv_unit] at h
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) x
  have hw := congrArg (fun S => (TopCat.toSSetObjEquiv WeightSpace.{u} (op ⦋n⦌) S w).down) hx
  change ((((sSetTopAdj.unit.app (functor.obj K)).app (op ⦋n⦌) x).down ≫ realizedWeightMap K)
    (.up w)).down = w.map x.1 at hw
  rw [sSetTopAdj_unit_app_app_down] at hw
  unfold labelWeights realizationPoint
  rw [toTopHomeo_symm_apply]
  exact hw

/-- Applying a simplicial map changes the simplex carried by a labeled point
and preserves its label weights. -/
theorem labelWeights_naturality {K L : SSet.{u}} (f : K ⟶ L) (z : |functor.obj K|) :
    labelWeights L (toTop.map (functor.map f) z) = labelWeights K z := by
  obtain ⟨n, x, w, rfl⟩ := exists_realizationPoint z
  rw [realizationPoint_naturality, labelWeights_realizationPoint, labelWeights_realizationPoint]
  rfl

private theorem realizedVertex_realizationPoint {K : SSet.{u}} (v : K _⦋0⦌) :
    realizedVertex v = realizationPoint v (.single 0) := by
  change TopCat.toSSetObjEquiv |K| (op ⦋0⦌) ((sSetTopAdj.unit.app K).app _ v) default = _
  change (show SimplexCategory.toTop.obj ⦋0⦌ ⟶ |K| from
    ((sSetTopAdj.unit.app K).app (op ⦋0⦌) v).down) (.up default) = _
  rw [sSetTopAdj_unit_app_app_down]
  unfold realizationPoint
  rw [toTopHomeo_symm_apply]
  exact congrArg (fun w : StdSimplex ℝ (Fin 1) =>
    toTop.map (yonedaEquiv.symm v) (toTopSimplex.inv.app ⦋0⦌ (.up w))) (Subsingleton.elim _ _)

/-- The chosen lift of a vertex carries all its weight at label zero. -/
theorem labelWeights_vertex {K : SSet.{u}} (v : K _⦋0⦌) :
    labelWeights K (realizedVertex (vertex v)) = .single 0 := by
  rw [realizedVertex_realizationPoint, labelWeights_realizationPoint, StdSimplex.map_single]
  rfl

/-- The set of actual realized points with positive weight at a given label. -/
def positiveLabelLocus (K : SSet.{u}) (k : ℕ) : Set |functor.obj K| :=
  {z | 0 < (labelWeights K z).weights k}

/-- Each positive label locus is open in the actual realization. -/
theorem isOpen_positiveLabelLocus (K : SSet.{u}) (k : ℕ) : IsOpen (positiveLabelLocus K k) :=
  isOpen_lt continuous_const ((StdSimplex.continuous_weights_apply ℝ k).comp (labelWeights K).continuous)

private theorem mem_positiveLabelLocus_iff_support {K : SSet.{u}} {k : ℕ} {z : |functor.obj K|} :
    z ∈ positiveLabelLocus K k ↔ k ∈ (labelWeights K z).weights.support := by
  change 0 < (labelWeights K z).weights k ↔ _
  rw [Finsupp.mem_support_iff]
  exact ⟨ne_of_gt, fun h => lt_of_le_of_ne ((labelWeights K z).nonneg k) h.symm⟩

/-- The positive label loci cover the actual realization. -/
theorem iUnion_positiveLabelLocus (K : SSet.{u}) : ⋃ k, positiveLabelLocus K k = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨k, hk⟩ := (labelWeights K z).support_weights_nonempty
  exact Set.mem_iUnion.mpr ⟨k, mem_positiveLabelLocus_iff_support.mpr hk⟩

/-- A label is positive on a characteristic point exactly when it is the
label of an original barycentric coordinate of positive weight. -/
theorem mem_positiveLabelLocus_realizationPoint {K : SSet.{u}} {n : ℕ}
    (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) (k : ℕ) :
    realizationPoint x w ∈ positiveLabelLocus K k ↔
      ∃ i : Fin (n + 1), x.1 i = k ∧ 0 < w.weights i := by
  have hnonneg : 0 ≤ w.weights := by
    intro i
    exact w.nonneg i
  rw [mem_positiveLabelLocus_iff_support, labelWeights_realizationPoint, StdSimplex.weights_map,
    Finsupp.support_mapDomain_of_nonneg hnonneg, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, hk⟩
    exact ⟨i, hk, lt_of_le_of_ne (w.nonneg i) (Finsupp.mem_support_iff.mp hi).symm⟩
  · rintro ⟨i, hk, hi⟩
    exact ⟨i, Finsupp.mem_support_iff.mpr (ne_of_gt hi), hk⟩

/-- At the chosen lift of a vertex the positive label is exactly zero. -/
theorem mem_positiveLabelLocus_vertex {K : SSet.{u}} (v : K _⦋0⦌) (k : ℕ) :
    realizedVertex (vertex v) ∈ positiveLabelLocus K k ↔ k = 0 := by
  rw [mem_positiveLabelLocus_iff_support, labelWeights_vertex]
  simp

end

end HigherToposTheory.LabeledSimplicialResolution
