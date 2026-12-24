module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Basic
public import HigherToposTheory.Chapter1.RealizedSimplexBoundary
public import HigherToposTheory.Chapter1.SphereExtendsToBall
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Extending maps into spheres

Two classical facts about the sphere `Sᵐ` enter the proof of
[HTT Corollary 7.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=758)
(April 9, 2017, printed p. 740).

* A continuous map `Sᵏ⁻¹ → Sᵐ` with `k ≤ m` extends over the disk `Dᵏ`. We approximate the map
  by a differentiable map `ℝᵏ → ℝᵐ⁺¹` (Stone–Weierstrass), so that the radial projection of the
  approximation is homotopic to the given map. The cone on the image of the approximation is the
  image of a differentiable map defined on `ℝᵏ ∖ {0}`, so by the easy case of Sard's theorem it
  misses a ray. The radial projection then misses a point, and a sphere minus a point contracts
  onto the antipode. Both homotopies are the radial projections of straight segments between
  non-antipodal maps.
* `Sᵐ` is a neighbourhood extensor for normal spaces: by Tietze, a map from a closed subset into
  `Sᵐ ⊆ ℝᵐ⁺¹` extends to a map into `ℝᵐ⁺¹`, and its radial projection is defined where it does not
  vanish.

The extension statement is also given for the realized boundary inclusion `|∂Δᵏ| → |Δᵏ|` and for
the boundary of the topological simplex.
-/

public section

open Convexity Metric Set
open scoped Topology unitInterval Simplicial

universe u

namespace HigherToposTheory.SphereMapExtension

noncomputable section

section Normalize

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial projection of a nonzero vector to the unit sphere. -/
@[expose] def sphereNormalize (v : F) (hv : v ≠ 0) : sphere (0 : F) 1 :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv)⟩

@[simp]
theorem coe_sphereNormalize (v : F) (hv : v ≠ 0) : (sphereNormalize v hv : F) = ‖v‖⁻¹ • v :=
  rfl

theorem sphereNormalize_of_norm_eq_one {v : F} (hv : v ≠ 0) (h : ‖v‖ = 1) :
    (sphereNormalize v hv : F) = v := by
  simp [h]

/-- Radial projection of a nonvanishing continuous family is continuous. -/
theorem continuous_sphereNormalize {T : Type*} [TopologicalSpace T] {φ : T → F}
    (hφ : Continuous φ) (h : ∀ t, φ t ≠ 0) : Continuous fun t ↦ sphereNormalize (φ t) (h t) :=
  ((hφ.norm.inv₀ fun t ↦ norm_ne_zero_iff.2 (h t)).smul hφ).subtype_mk _

/-- A segment between two non-antipodal unit vectors avoids the origin. -/
theorem segment_ne_zero {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ -b) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) : (1 - s) • a + s • b ≠ 0 := by
  intro h
  have h' : (1 - s) • a = -(s • b) := eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm h'
  rw [norm_neg, norm_smul, norm_smul, ha, hb, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg hs₀] at hn
  have hs : s = 1 / 2 := by linarith
  subst hs
  apply hab
  have h'' : (1 / 2 : ℝ) • a = (1 / 2 : ℝ) • (-b) := by
    rw [smul_neg]
    norm_num at h' ⊢
    exact h'
  exact smul_right_injective F (by norm_num) h''

/-- Two maps into the unit sphere that are nowhere antipodal are homotopic, through the radial
projection of the straight segment between them. -/
theorem homotopic_of_ne_neg {T : Type*} [TopologicalSpace T] (a b : C(T, sphere (0 : F) 1))
    (h : ∀ t, (a t : F) ≠ -(b t : F)) : a.Homotopic b := by
  have hne (p : I × T) : (1 - (p.1 : ℝ)) • (a p.2 : F) + (p.1 : ℝ) • (b p.2 : F) ≠ 0 :=
    segment_ne_zero (mem_sphere_zero_iff_norm.1 (a p.2).2) (mem_sphere_zero_iff_norm.1 (b p.2).2)
      (h p.2) p.1.2.1 p.1.2.2
  refine ⟨{ toFun := fun p ↦ sphereNormalize _ (hne p)
            continuous_toFun := continuous_sphereNormalize (by fun_prop) hne
            map_zero_left := fun t ↦ ?_
            map_one_left := fun t ↦ ?_ }⟩
  · apply Subtype.ext
    simp [mem_sphere_zero_iff_norm.1 (a t).2]
  · apply Subtype.ext
    simp [mem_sphere_zero_iff_norm.1 (b t).2]

end Normalize

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The real-valued differentiable functions on a normed space, as a subalgebra of the
continuous functions. -/
private def differentiableSubalgebra (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subalgebra ℝ C(E, ℝ) where
  carrier := {g | Differentiable ℝ g}
  mul_mem' ha hb := ha.mul hb
  add_mem' ha hb := ha.add hb
  algebraMap_mem' r := by
    change Differentiable ℝ fun _ ↦ r
    exact differentiable_const r

private theorem differentiableSubalgebra_separatesPoints (k : ℕ) :
    (differentiableSubalgebra (Euc k)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (PiLp.ext h)
  refine ⟨_, ⟨⟨EuclideanSpace.proj i, (EuclideanSpace.proj i).continuous⟩,
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable, rfl⟩, ?_⟩
  simpa using hi

/-- A continuous map from the unit sphere of `ℝᵏ` to the unit sphere of `ℝᵐ⁺¹` is uniformly
within distance less than `1` of a differentiable map `ℝᵏ → ℝᵐ⁺¹`. -/
private theorem exists_differentiable_near {k m : ℕ}
    (f : C(sphere (0 : Euc k) 1, sphere (0 : Euc (m + 1)) 1)) :
    ∃ P : Euc k → Euc (m + 1), Differentiable ℝ P ∧
      ∀ v : sphere (0 : Euc k) 1, ‖P v - (f v : Euc (m + 1))‖ < 1 := by
  obtain ⟨f', hf'⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(sphere (0 : Euc (m + 1)) 1, Euc (m + 1))).comp f)
  have hf'v (v : sphere (0 : Euc k) 1) : f' v = (f v : Euc (m + 1)) :=
    DFunLike.congr_fun hf' v
  have hε : (0 : ℝ) < 1 / (m + 1) := by positivity
  choose p hpA hp using fun j : Fin (m + 1) ↦
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (differentiableSubalgebra_separatesPoints k)
      (⟨fun x ↦ f' x j, by fun_prop⟩ : C(Euc k, ℝ)) (isCompact_sphere 0 1) hε
  refine ⟨fun x ↦ WithLp.toLp 2 fun j ↦ p j x, ?_, fun v ↦ ?_⟩
  · have hd : Differentiable ℝ fun x ↦ fun j ↦ p j x := differentiable_pi.2 fun j ↦ hpA j
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) ↦ ℝ).symm.differentiable.comp hd
  · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, one_pow]
    have hj (j : Fin (m + 1)) : ‖(WithLp.toLp 2 (fun j ↦ p j v) - (f v : Euc (m + 1))) j‖ ^ 2 <
        (1 / (m + 1)) ^ 2 := by
      have h := hp j v v.2
      rw [← hf'v]
      simp only [ContinuousMap.coe_mk] at h
      simp only [PiLp.sub_apply]
      exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    calc ∑ j, ‖(WithLp.toLp 2 (fun j ↦ p j v) - (f v : Euc (m + 1))) j‖ ^ 2
        < ∑ _j : Fin (m + 1), (1 / ((m : ℝ) + 1)) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hj j
      _ = 1 / (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

/-- **Sard, easy case.** For a differentiable map `P : ℝᵏ → ℝᵐ⁺¹` with `k < m + 1`, the cone
`{‖w‖ • P (w / ‖w‖)}` over the image of the unit sphere misses some nonzero vector. -/
private theorem exists_ne_cone {k m : ℕ} (hkm : k < m + 1) {P : Euc k → Euc (m + 1)}
    (hP : Differentiable ℝ P) :
    ∃ q : Euc (m + 1), q ≠ 0 ∧ ∀ w : Euc k, w ≠ 0 → ‖w‖ • P (‖w‖⁻¹ • w) ≠ q := by
  let ψ : Euc k → Euc (m + 1) := fun w ↦ ‖w‖ • P (‖w‖⁻¹ • w)
  have hψ : DifferentiableOn ℝ ψ {0}ᶜ := by
    intro w hw
    have hw : w ≠ 0 := hw
    have hn : DifferentiableAt ℝ (fun w : Euc k ↦ ‖w‖) w := differentiableAt_id.norm ℝ hw
    have hinv : DifferentiableAt ℝ (fun w : Euc k ↦ ‖w‖⁻¹) w :=
      hn.inv (norm_ne_zero_iff.2 hw)
    exact (hn.smul ((hP _).comp w (hinv.smul differentiableAt_id))).differentiableWithinAt
  have hdim : dimH ({0}ᶜ : Set (Euc k)) < Module.finrank ℝ (Euc (m + 1)) := by
    refine (dimH_mono (subset_univ _)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact_mod_cast hkm
  obtain ⟨q, hq0, hq⟩ := (hψ.dense_compl_image_of_dimH_lt_finrank hdim).inter_open_nonempty
    {0}ᶜ isOpen_compl_singleton ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨q, hq0, fun w hw he ↦ hq ⟨w, hw, he⟩⟩

/-- **Maps of low-dimensional spheres extend over the disk.** Every continuous map from the unit
sphere `Sᵏ⁻¹ ⊆ ℝᵏ` to `Sᵐ ⊆ ℝᵐ⁺¹` with `k ≤ m` extends over the closed unit ball `Dᵏ`. For `k = 0`
the sphere is empty and the statement says that `Sᵐ` is nonempty. -/
theorem exists_extension_closedBall {k m : ℕ} (hkm : k ≤ m)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :
    ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      ∀ v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, g ⟨v, sphere_subset_closedBall v.2⟩ = f v := by
  obtain _ | n := k
  · obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := (0 : Euc (m + 1))) (r := 1)).2 zero_le_one
    refine ⟨ContinuousMap.const _ ⟨y, hy⟩, fun v ↦ absurd v.2 ?_⟩
    rw [Subsingleton.elim v.val 0]
    simp
  obtain ⟨P, hP, hPf⟩ := exists_differentiable_near f
  obtain ⟨q, hq0, hq⟩ := exists_ne_cone (by lia) hP
  have hP0 (v : sphere (0 : Euc (n + 1)) 1) : P v ≠ 0 := by
    intro h
    have := hPf v
    rw [h, zero_sub, norm_neg, mem_sphere_zero_iff_norm.1 (f v).2] at this
    exact lt_irrefl _ this
  let g' : C(sphere (0 : Euc (n + 1)) 1, sphere (0 : Euc (m + 1)) 1) :=
    ⟨fun v ↦ sphereNormalize (P v) (hP0 v),
      continuous_sphereNormalize (hP.continuous.comp continuous_subtype_val) hP0⟩
  let p : sphere (0 : Euc (m + 1)) 1 := sphereNormalize q hq0
  let np : sphere (0 : Euc (m + 1)) 1 := ⟨-(p : Euc (m + 1)), by simp⟩
  have h₁ : f.Homotopic g' := by
    refine homotopic_of_ne_neg f g' fun v he ↦ ?_
    have hfv := mem_sphere_zero_iff_norm.1 (f v).2
    set c := ‖P v‖ with hc
    have he' : c⁻¹ • P v = -(f v : Euc (m + 1)) := by
      rw [he, neg_neg]
      rfl
    have hn : c ≠ 0 := norm_ne_zero_iff.2 (hP0 v)
    have key : P v = c • -(f v : Euc (m + 1)) := by
      rw [← he', smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hlt := hPf v
    have hsub : c • -(f v : Euc (m + 1)) - f v = -((c + 1) • (f v : Euc (m + 1))) := by
      rw [smul_neg, add_smul, one_smul]
      abel
    rw [key, hsub, norm_neg, norm_smul, hfv, mul_one,
      Real.norm_of_nonneg (by positivity)] at hlt
    linarith [norm_nonneg (P v)]
  have h₂ : g'.Homotopic (ContinuousMap.const _ np) := by
    refine homotopic_of_ne_neg g' _ fun v he ↦ ?_
    change ‖P v‖⁻¹ • P v = -(-(‖q‖⁻¹ • q)) at he
    rw [neg_neg] at he
    have hPn : 0 < ‖P v‖ := norm_pos_iff.2 (hP0 v)
    have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
    have hv : ‖(v : Euc (n + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    let w : Euc (n + 1) := (‖q‖ / ‖P v‖) • (v : Euc (n + 1))
    have hw : ‖w‖ = ‖q‖ / ‖P v‖ := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; positivity)
    apply hq w hw0
    have hwv : ‖w‖⁻¹ • w = v := by
      rw [hw, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hwv, hw]
    calc (‖q‖ / ‖P v‖) • P v = ‖q‖ • (‖P v‖⁻¹ • P v) := by
          rw [smul_smul, div_eq_mul_inv]
      _ = q := by rw [he, smul_smul, mul_inv_cancel₀ hqn.ne', one_smul]
  obtain ⟨g, hg⟩ :=
    (SphereExtendsToBall.homotopic_const_iff_exists_extension n f).1 ⟨np, h₁.trans h₂⟩
  refine ⟨g, fun v ↦ ?_⟩
  have hv := SphereExtendsToBall.sphereInclusion_val n v
  exact (congrArg g (Subtype.ext hv.symm)).trans (DFunLike.congr_fun hg v)

/-- **Maps from a realized simplex boundary into a sphere extend over the simplex.** For `k ≤ m`,
every continuous map `|∂Δᵏ| → Sᵐ` extends along the realized boundary inclusion. -/
theorem exists_extension_realizedSimplex {k m : ℕ} (hkm : k ≤ m)
    (g : C(|(∂Δ[k] : SSet.{u})|, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :
    ∃ G : C(|(Δ[k] : SSet.{u})|, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      ∀ z, G (SSet.toTop.map (SSet.boundary k).ι z) = g z := by
  let f : C(sphere (0 : Euc k) 1, sphere (0 : Euc (m + 1)) 1) :=
    ⟨fun v ↦ g ((RealizedSimplex.sphereHomeo k).symm (ULift.up v)),
      g.continuous.comp ((RealizedSimplex.sphereHomeo k).symm.continuous.comp continuous_uliftUp)⟩
  obtain ⟨G₀, hG₀⟩ := exists_extension_closedBall hkm f
  refine ⟨⟨fun y ↦ G₀ (RealizedSimplex.diskHomeo k y).down,
    G₀.continuous.comp (continuous_uliftDown.comp (RealizedSimplex.diskHomeo k).continuous)⟩,
    fun z ↦ ?_⟩
  have hsq := DFunLike.congr_fun
    (congrArg TopCat.Hom.hom (RealizedSimplex.boundary_disk_square k)) z
  change G₀ (RealizedSimplex.diskHomeo k (SSet.toTop.map (SSet.boundary k).ι z)).down = g z
  change RealizedSimplex.diskHomeo k (SSet.toTop.map (SSet.boundary k).ι z) =
    TopCat.diskBoundaryInclusion k (RealizedSimplex.sphereHomeo k z) at hsq
  rw [hsq]
  have hv := hG₀ (RealizedSimplex.sphereHomeo k z).down
  refine Eq.trans ?_ (hv.trans ?_)
  · rfl
  · exact congrArg g ((RealizedSimplex.sphereHomeo k).symm_apply_apply z)

/-- The realized simplex identifies with the closed unit ball so that the realized boundary is the
unit sphere: a homeomorphism from the topological simplex to the closed ball carrying the
points with a vanishing barycentric coordinate exactly to the unit sphere. -/
theorem exists_simplex_homeomorph_closedBall (k : ℕ) :
    ∃ e : StdSimplex ℝ (Fin (k + 1)) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ∀ w, (e w : EuclideanSpace ℝ (Fin k)) ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↔
        w ∈ RealizedSimplex.boundaryPoints k := by
  let h := ⦋k⦌.toTopHomeo.{0}
  let e := h.symm.trans ((RealizedSimplex.diskHomeo.{0} k).trans Homeomorph.ulift)
  have hsq (z : |(∂Δ[k] : SSet.{0})|) :
      RealizedSimplex.diskHomeo k (SSet.toTop.map (SSet.boundary k).ι z) =
        TopCat.diskBoundaryInclusion k (RealizedSimplex.sphereHomeo k z) :=
    DFunLike.congr_fun (congrArg TopCat.Hom.hom (RealizedSimplex.boundary_disk_square k)) z
  refine ⟨e, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := (RealizedSimplex.sphereHomeo.{0} k).surjective (ULift.up ⟨_, hw⟩)
    let w' := (RealizedSimplex.boundaryHomeo.{0} k z).val
    have hw' : w' = w := by
      apply e.injective
      change (RealizedSimplex.diskHomeo k (h.symm w')).down =
        (RealizedSimplex.diskHomeo k (h.symm w)).down
      rw [show w' = h (SSet.toTop.map (SSet.boundary k).ι z) from
        RealizedSimplex.boundaryHomeo_apply k z, Homeomorph.symm_apply_apply, hsq, hz]
      apply Subtype.ext
      rfl
    exact hw' ▸ (RealizedSimplex.boundaryHomeo.{0} k z).2
  · obtain ⟨z, hz⟩ := (RealizedSimplex.boundaryHomeo.{0} k).surjective ⟨w, hw⟩
    have hwz : w = h (SSet.toTop.map (SSet.boundary k).ι z) :=
      (congrArg Subtype.val hz).symm.trans (RealizedSimplex.boundaryHomeo_apply k z)
    change ((RealizedSimplex.diskHomeo k (h.symm w)).down : EuclideanSpace ℝ (Fin k)) ∈ _
    rw [hwz, Homeomorph.symm_apply_apply, hsq]
    exact (RealizedSimplex.sphereHomeo k z).down.2

/-- **Neighbourhood extension into a sphere.** A continuous map from a closed subset of a normal
space into the unit sphere of `ℝᵐ⁺¹` extends continuously to an open neighbourhood of the
subset. -/
theorem exists_isOpen_extension {Z : Type*} [TopologicalSpace Z] [NormalSpace Z] {m : ℕ}
    {C : Set Z} (hC : IsClosed C) (h : C(C, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :
    ∃ V : Set Z, IsOpen V ∧ ∃ hCV : C ⊆ V,
      ∃ H : C(V, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
        ∀ c : C, H ⟨c, hCV c.2⟩ = h c := by
  obtain ⟨H', hH'⟩ := ContinuousMap.exists_restrict_eq hC
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(sphere (0 : Euc (m + 1)) 1, Euc (m + 1))).comp h)
  have hH'c (c : C) : H' c = (h c : Euc (m + 1)) := DFunLike.congr_fun hH' c
  have hne (c : C) : H' c ≠ 0 := by
    rw [hH'c]
    exact ne_zero_of_mem_sphere one_ne_zero (h c)
  refine ⟨H' ⁻¹' {0}ᶜ, isOpen_compl_singleton.preimage H'.continuous, fun c hc ↦ hne ⟨c, hc⟩,
    ⟨fun v ↦ sphereNormalize (H' v) v.2,
      continuous_sphereNormalize (H'.continuous.comp continuous_subtype_val) fun v ↦ v.2⟩,
    fun c ↦ Subtype.ext ?_⟩
  show (sphereNormalize (H' c) (hne c) : Euc (m + 1)) = h c
  have hn : ‖H' c‖ = 1 := by
    rw [hH'c]
    exact mem_sphere_zero_iff_norm.1 (h c).2
  rw [sphereNormalize_of_norm_eq_one (hne c) hn, hH'c]

end

end HigherToposTheory.SphereMapExtension
