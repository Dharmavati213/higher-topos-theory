module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Extending sphere maps over the ball

In the proof of
[HTT Proposition 5.3.1.15, April 9, 2017, printed p. 385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=403),
a free nullhomotopy supplies an extension over a ball. The radial map from
the cylinder on the sphere is a quotient map. Its only nontrivial fiber is
over the center, which is where the homotopy is constant.
-/

public section

open Metric
open scoped Topology unitInterval

universe u

namespace HigherToposTheory.SphereExtendsToBall

noncomputable section

private abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev UnitSphere (n : ℕ) := sphere (0 : Euclidean n) 1
private abbrev UnitBall (n : ℕ) := closedBall (0 : Euclidean n) 1

/-- The actual inclusion of the Euclidean unit sphere into the closed unit ball. -/
def sphereInclusion (n : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toFun x := ⟨x.val, sphere_subset_closedBall x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] theorem sphereInclusion_val (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereInclusion n x).val = x.val := by rfl

private def center (n : ℕ) : UnitBall n := ⟨0, by simp⟩

private theorem norm_sphere {n : ℕ} (x : UnitSphere n) : ‖x.val‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.property

private theorem norm_radial {n : ℕ} (t : I) (x : UnitSphere n) : ‖t.val • x.val‖ = t.val := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1, norm_sphere x, mul_one]

private def radial (n : ℕ) : C(I × UnitSphere n, UnitBall n) where
  toFun p := ⟨p.1.val • p.2.val, mem_closedBall_zero_iff.mpr
    ((norm_radial p.1 p.2).trans_le p.1.property.2)⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private theorem radial_zero (n : ℕ) (x : UnitSphere n) : radial n (0, x) = center n := by
  apply Subtype.ext
  exact zero_smul ℝ x.val

private theorem radial_one (n : ℕ) (x : UnitSphere n) : radial n (1, x) = sphereInclusion n x := by
  apply Subtype.ext
  exact one_smul ℝ x.val

private theorem radial_surjective (n : ℕ) : Function.Surjective (radial n) := by
  rintro ⟨y, hy⟩
  by_cases hzero : y = 0
  · subst y
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Euclidean n)) (r := 1)).2 zero_le_one
    exact ⟨(0, ⟨x, hx⟩), radial_zero n ⟨x, hx⟩⟩
  · have hnorm : ‖y‖ ≠ 0 := (norm_pos_iff.2 hzero).ne'
    let t : I := ⟨‖y‖, norm_nonneg _, mem_closedBall_zero_iff.mp hy⟩
    let x : UnitSphere n := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
        inv_mul_cancel₀ hnorm])⟩
    refine ⟨(t, x), Subtype.ext ?_⟩
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]

private theorem radial_quotient (n : ℕ) : Topology.IsQuotientMap (radial n) := by
  let : CompactSpace (UnitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Euclidean n) 1)
  exact Topology.IsQuotientMap.of_surjective_continuous (radial_surjective n) (radial n).continuous

private theorem homotopy_factors {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    {f : C(UnitSphere n, Y)} {y : Y} (H : (ContinuousMap.const (UnitSphere n) y).Homotopy f) :
    Function.FactorsThrough H.toContinuousMap (radial n) := by
  rintro ⟨t, x⟩ ⟨s, z⟩ h
  have hval := congrArg Subtype.val h
  change t.val • x.val = s.val • z.val at hval
  have ht : t = s := Subtype.ext (by simpa only [norm_radial] using congrArg norm hval)
  subst s
  by_cases hzero : t.val = 0
  · have ht : t = 0 := Subtype.ext hzero
    subst t
    exact (H.apply_zero x).trans (H.apply_zero z).symm
  · have hz : x = z := Subtype.ext ((smul_right_injective (Euclidean n) hzero) hval)
    subst z
    rfl

/-- A sphere map is freely nullhomotopic exactly when it has a continuous
extension over the actual closed ball, with equality on the prescribed sphere. -/
theorem homotopic_const_iff_exists_extension (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Y)) :
    (∃ y : Y, f.Homotopic (ContinuousMap.const _ y)) ↔
      ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Y), g.comp (sphereInclusion n) = f := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨H⟩ := h.symm
    let q := radial_quotient n
    let g := q.lift H.toContinuousMap (homotopy_factors H)
    refine ⟨g, ContinuousMap.ext fun x ↦ ?_⟩
    have hcomp := DFunLike.congr_fun (q.lift_comp H.toContinuousMap (homotopy_factors H)) (1, x)
    change g (radial n (1, x)) = H (1, x) at hcomp
    rw [radial_one, H.apply_one] at hcomp
    exact hcomp
  · rintro ⟨g, hg⟩
    refine ⟨g (center n), ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := g.comp (radial n)
      map_zero_left := fun x ↦ congrArg g (radial_zero n x)
      map_one_left := fun x ↦ (congrArg g (radial_one n x)).trans (DFunLike.congr_fun hg x) }⟩⟩

end

end HigherToposTheory.SphereExtendsToBall
