module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.RealizedSimplexBoundaryCoordinates
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Simplicial sphere maps and continuous sphere maps

The actual simplicial boundary of the `(n + 1)`-simplex realizes to the
Euclidean unit sphere of dimension `n`. The compactly generated
realization–singular adjunction identifies the corresponding sphere maps
naturally in the target. This is the sphere-domain comparison in
[HTT Remark 5.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400)
(April 9, 2017, printed p. 382). The dimension convention follows
[Hub #2410](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2410).
-/

public section

open CategoryTheory Convexity SSet Simplicial
open Set
open scoped BigOperators Topology

universe u

namespace HigherToposTheory.SingularSphereComparison

noncomputable section

private abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private def coordinateSum (n : ℕ) : Ambient n →L[ℝ] ℝ :=
  ∑ i, EuclideanSpace.proj i

private theorem coordinateSum_apply {n : ℕ} (x : Ambient n) :
    coordinateSum n x = ∑ i, x i := by
  simp [coordinateSum]

private def simplexBody (n : ℕ) : Set (Ambient n) :=
  (⋂ i : Fin (n + 1), EuclideanSpace.proj i ⁻¹' Ici (0 : ℝ)) ∩
    coordinateSum n ⁻¹' Iic 1

private theorem mem_simplexBody {n : ℕ} {x : Ambient n} :
    x ∈ simplexBody n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  simp [simplexBody, coordinateSum_apply]

private theorem convex_simplexBody (n : ℕ) : Convex ℝ (simplexBody n) := by
  exact (convex_iInter fun i ↦ (convex_Ici (0 : ℝ)).linear_preimage
    (EuclideanSpace.proj i).toLinearMap).inter
    ((convex_Iic 1).linear_preimage (coordinateSum n).toLinearMap)

private theorem mem_interior_simplexBody {n : ℕ} {x : Ambient n} :
    x ∈ interior (simplexBody n) ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
  have hproj (i : Fin (n + 1)) : Function.Surjective
      (EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ) := by
    intro r
    exact ⟨EuclideanSpace.single i r, by simp⟩
  have hsum : Function.Surjective (coordinateSum n) := by
    intro r
    refine ⟨EuclideanSpace.single 0 r, ?_⟩
    simp [coordinateSum_apply, PiLp.single_apply]
  have hcoord (i : Fin (n + 1)) :
      interior ((EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ) ⁻¹' Ici 0) =
        EuclideanSpace.proj i ⁻¹' Ioi 0 := by
    rw [ContinuousLinearMap.interior_preimage _ (hproj i), interior_Ici]
  rw [simplexBody, interior_inter, interior_iInter_of_finite,
    ContinuousLinearMap.interior_preimage _ hsum, interior_Iic]
  simp only [hcoord]
  simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi, mem_Iio,
    coordinateSum_apply, EuclideanSpace.coe_proj]

private theorem interior_simplexBody_nonempty (n : ℕ) :
    (interior (simplexBody n)).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ ↦ 1 / ((n : ℝ) + 2)), mem_interior_simplexBody.2 ⟨?_, ?_⟩⟩
  · intro i
    change 0 < 1 / ((n : ℝ) + 2)
    positivity
  · change (∑ _ : Fin (n + 1), 1 / ((n : ℝ) + 2)) < 1
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one, mul_one_div, div_lt_one (by positivity)]
    linarith

/-- Drop the last barycentric coordinate. The inverse reinstalls it as one minus
the sum of the retained coordinates. -/
private def simplexChart (n : ℕ) : StdSimplex ℝ (Fin (n + 2)) ≃ₜ simplexBody n := by
  let f (w : StdSimplex ℝ (Fin (n + 2))) : Ambient n :=
    WithLp.toLp 2 (fun i ↦ w.weights i.castSucc)
  have omitted (w : StdSimplex ℝ (Fin (n + 2))) :
      w.weights (Fin.last (n + 1)) = 1 - ∑ i : Fin (n + 1), w.weights i.castSucc := by
    have h := w.total
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_castSucc] at h
    linarith
  let g (w : StdSimplex ℝ (Fin (n + 2))) : simplexBody n :=
    ⟨f w, mem_simplexBody.2 ⟨fun i ↦ w.nonneg i.castSucc, by
      change (∑ i : Fin (n + 1), w.weights i.castSucc) ≤ 1
      exact sub_nonneg.mp ((omitted w) ▸ w.nonneg (Fin.last (n + 1)))⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro w v h
      have hc (i : Fin (n + 1)) : w.weights i.castSucc = v.weights i.castSucc :=
        congrArg (fun x : simplexBody n ↦ x.val i) h
      ext i
      refine Fin.lastCases ?_ hc i
      rw [omitted, omitted]
      simp only [hc]
    · intro x
      obtain ⟨hn, hs⟩ := mem_simplexBody.1 x.prop
      let weights : Fin (n + 2) → ℝ :=
        Fin.lastCases (1 - ∑ i, x.val i) (fun i ↦ x.val i)
      let w : StdSimplex ℝ (Fin (n + 2)) :=
        { weights := Finsupp.equivFunOnFinite.symm weights
          nonneg := fun i ↦ by
            change 0 ≤ weights i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [weights] using sub_nonneg.mpr hs
            · simpa [weights] using hn j
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            change ∑ i, weights i = 1
            rw [Fin.sum_univ_castSucc]
            simp [weights] }
      refine ⟨w, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      change weights i.castSucc = x.val i
      simp [weights]
  have hf : Continuous f :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ StdSimplex.continuous_weights_apply ℝ i.castSucc)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
    (hf.subtype_mk _)

private theorem simplexChart_apply {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2)))
    (i : Fin (n + 1)) : (simplexChart n w).val i = w.weights i.castSucc := by
  rfl

private theorem isCompact_simplexBody (n : ℕ) : IsCompact (simplexBody n) := by
  rw [isCompact_iff_compactSpace]
  exact (simplexChart n).compactSpace

private theorem chart_mem_frontier {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2))) :
    (simplexChart n w).val ∈ frontier (simplexBody n) ↔
      w ∈ RealizedSimplexBoundaryCoordinates.barycentricBoundary (n + 1) := by
  rw [frontier, (isCompact_simplexBody n).isClosed.closure_eq, mem_sdiff,
    mem_interior_simplexBody]
  simp only [(simplexChart n w).prop, true_and, simplexChart_apply]
  have h := w.total
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_castSucc] at h
  change (¬ ((∀ i : Fin (n + 1), 0 < w.weights i.castSucc) ∧
    (∑ i : Fin (n + 1), w.weights i.castSucc) < 1)) ↔ ∃ i, w.weights i = 0
  constructor
  · intro hw
    push Not at hw
    by_cases hp : ∀ i : Fin (n + 1), 0 < w.weights i.castSucc
    · exact ⟨Fin.last (n + 1), le_antisymm (by linarith [hw hp]) (w.nonneg _)⟩
    · push Not at hp
      obtain ⟨i, hi⟩ := hp
      exact ⟨i.castSucc, le_antisymm hi (w.nonneg _)⟩
  · rintro ⟨i, hi⟩ ⟨hp, hs⟩
    revert hi
    refine Fin.lastCases ?_ (fun j hj ↦ (ne_of_gt (hp j)) hj) i
    intro hi
    linarith

private def barycentricFrontierHomeo (n : ℕ) :
    RealizedSimplexBoundaryCoordinates.barycentricBoundary (n + 1) ≃ₜ
      frontier (simplexBody n) := by
  let f (w : RealizedSimplexBoundaryCoordinates.barycentricBoundary (n + 1)) :
      frontier (simplexBody n) :=
    ⟨(simplexChart n w.val).val, (chart_mem_frontier _).2 w.prop⟩
  let g (x : frontier (simplexBody n)) : simplexBody n :=
    ⟨x.val, (isCompact_simplexBody n).isClosed.frontier_subset x.prop⟩
  let inv (x : frontier (simplexBody n)) :
      RealizedSimplexBoundaryCoordinates.barycentricBoundary (n + 1) :=
    ⟨(simplexChart n).symm (g x), (chart_mem_frontier _).1 (by
      rw [Homeomorph.apply_symm_apply]
      exact x.prop)⟩
  exact
    { toFun := f
      invFun := inv
      left_inv := fun w ↦ Subtype.ext ((simplexChart n).symm_apply_apply w.val)
      right_inv := fun x ↦ Subtype.ext (congrArg (fun y : simplexBody n ↦ y.val) ((simplexChart n).apply_symm_apply (g x)))
      continuous_toFun := (continuous_subtype_val.comp
        ((simplexChart n).continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((simplexChart n).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }

/-- The actual geometric realization of `∂Δ[n+1]` is the Euclidean unit
sphere in `ℝ^(n+1)`. -/
def realizedBoundarySphereHomeo (n : ℕ) :
    |(∂Δ[n + 1] : SSet.{u})| ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  let h := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_simplexBody n) (interior_simplexBody_nonempty n) (isCompact_simplexBody n).isBounded
  exact (RealizedSimplexBoundaryCoordinates.boundaryHomeo (n + 1)).trans
    ((barycentricFrontierHomeo n).trans
      ((h.choose.image (frontier (simplexBody n))).trans (Homeomorph.setCongr h.choose_spec.2.2)))

private def sphereContinuousMapEquiv (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    (toTop.obj (∂Δ[n + 1] : SSet.{u}) ⟶ cgForgetToTop.obj Y) ≃
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, cgForgetToTop.obj Y) where
  toFun f := f.hom.comp (realizedBoundarySphereHomeo n).symm
  invFun g := TopCat.ofHom (g.comp (realizedBoundarySphereHomeo n))
  left_inv f := by
    ext x
    change f.hom ((realizedBoundarySphereHomeo n).symm (realizedBoundarySphereHomeo n x)) =
      f.hom x
    rw [Homeomorph.symm_apply_apply]
  right_inv g := by
    ext x
    change g (realizedBoundarySphereHomeo n ((realizedBoundarySphereHomeo n).symm x)) = g x
    rw [Homeomorph.apply_symm_apply]

/-- The actual CG realization–singular adjunction, transported across the
Euclidean sphere homeomorphism on the domain. -/
def singularSphereMapEquiv (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    ((∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y) ≃
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, cgForgetToTop.obj Y) :=
  (cgGeometricRealizationAdjunction.homEquiv _ Y).symm.trans
    (cgForgetToTopFullyFaithful.homEquiv.trans (sphereContinuousMapEquiv n Y))

/-- The correspondence commutes with postcomposition by an actual map of
compactly generated spaces. -/
theorem singularSphereMapEquiv_postcompose (n : ℕ) {Y Z : CompactlyGeneratedWeakHausdorff.{u}}
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y) (g : Y ⟶ Z) :
    singularSphereMapEquiv n Z (f ≫ cgSingular.map g) =
      (cgForgetToTop.map g).hom.comp (singularSphereMapEquiv n Y f) := by
  simp only [singularSphereMapEquiv, Equiv.trans_apply,
    cgGeometricRealizationAdjunction.homEquiv_naturality_right_symm]
  change sphereContinuousMapEquiv n Z
    (cgForgetToTop.map ((cgGeometricRealizationAdjunction.homEquiv _ Y).symm f ≫ g)) = _
  rw [Functor.map_comp]
  rfl

private theorem forgetAdjunct {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ cgSingular.obj Y) :
    cgForgetToTop.map ((cgGeometricRealizationAdjunction.homEquiv X Y).symm f) =
      (sSetTopAdj.homEquiv X (cgForgetToTop.obj Y)).symm (f ≫ (cgSingularIso.app Y).hom) := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp, cgGeometricRealization_counit_toTop,
    Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rfl

/-- Evaluating the sphere map at a realized simplicial vertex gives the value
of the actual singular vertex. -/
theorem singularSphereMapEquiv_vertex (n : ℕ) {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y) (v : Δ[0] ⟶ (∂Δ[n + 1] : SSet.{u})) :
    singularSphereMapEquiv n Y f (realizedBoundarySphereHomeo n (toTop.map v default)) =
      TopCat.toSSetObj₀Equiv
        (SSet.yonedaEquiv (v ≫ f ≫ (cgSingularIso.app Y).hom)) := by
  let k := (sSetTopAdj.homEquiv (∂Δ[n + 1] : SSet.{u}) (cgForgetToTop.obj Y)).symm
    (f ≫ (cgSingularIso.app Y).hom)
  have hk : sSetTopAdj.homEquiv _ _ k = f ≫ (cgSingularIso.app Y).hom :=
    Equiv.apply_symm_apply _ _
  rw [← hk, ← Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  change sphereContinuousMapEquiv n Y
    (cgForgetToTop.map ((cgGeometricRealizationAdjunction.homEquiv _ Y).symm f)) _ = _
  rw [forgetAdjunct]
  change k.hom
    ((realizedBoundarySphereHomeo n).symm (realizedBoundarySphereHomeo n (toTop.map v default))) =
    k.hom (toTop.map v default)
  rw [Homeomorph.symm_apply_apply]

end

end HigherToposTheory.SingularSphereComparison
