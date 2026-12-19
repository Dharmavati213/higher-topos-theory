module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Homotopy extension across a disk boundary

The cylinder on a closed unit ball retracts onto its bottom and sides by
projecting away from the point at time two over the center. The projection
lands on the bottom when the ray reaches time zero first, and otherwise
lands on the sphere. This is the homotopy extension step for attaching a
cell in the finite CW test of [HTT Remark 5.3.1.4, p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400).
-/

public section

open Metric Set
open scoped unitInterval

universe u v

namespace HigherToposTheory

noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

private abbrev Disk := ↥(closedBall (0 : E) 1)
private abbrev Sphere := ↥(sphere (0 : E) 1)
private abbrev Cylinder := I × Disk (E := E)

private def scale (p : Cylinder (E := E)) : ℝ := max (1 - (p.1 : ℝ) / 2) ‖(p.2 : E)‖

private theorem scale_pos (p : Cylinder (E := E)) : 0 < scale p := by
  have h : 0 < 1 - (p.1 : ℝ) / 2 := by linarith [unitInterval.le_one p.1]
  exact h.trans_le (le_max_left _ _)

private theorem scale_le_one (p : Cylinder (E := E)) : scale p ≤ 1 := by
  have h : ‖(p.2 : E)‖ ≤ 1 := by simpa only [dist_zero_right] using mem_closedBall.mp p.2.property
  exact max_le (by linarith [unitInterval.nonneg p.1]) h

private theorem continuous_scale : Continuous (scale (E := E)) := by
  unfold scale
  fun_prop

private def time (p : Cylinder (E := E)) : ℝ := 2 - (2 - (p.1 : ℝ)) / scale p

private theorem time_mem (p : Cylinder (E := E)) : time p ∈ I := by
  have ha : 1 - (p.1 : ℝ) / 2 ≤ scale p := le_max_left _ _
  have hb : (2 - (p.1 : ℝ)) / scale p ≤ 2 :=
    (div_le_iff₀ (scale_pos p)).2 (by linarith)
  have hc : 1 ≤ (2 - (p.1 : ℝ)) / scale p :=
    (le_div_iff₀ (scale_pos p)).2 (by linarith [scale_le_one p, unitInterval.le_one p.1])
  exact ⟨by unfold time; linarith, by unfold time; linarith⟩

private theorem continuous_time : Continuous (time (E := E)) :=
  continuous_const.sub ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
    continuous_scale fun p ↦ (scale_pos p).ne')

private def bottomRegion : Set (Cylinder (E := E)) :=
  {p | ‖(p.2 : E)‖ ≤ 1 - (p.1 : ℝ) / 2}

private def sideRegion : Set (Cylinder (E := E)) :=
  {p | 1 - (p.1 : ℝ) / 2 ≤ ‖(p.2 : E)‖}

private theorem time_eq_zero {p : Cylinder (E := E)} (hp : p ∈ bottomRegion) : time p = 0 := by
  have hs : scale p = 1 - (p.1 : ℝ) / 2 := max_eq_left hp
  have hd : (2 - (p.1 : ℝ)) / scale p = 2 :=
    (div_eq_iff (scale_pos p).ne').2 (by rw [hs]; ring)
  rw [time, hd, sub_self]

variable [NormedSpace ℝ E]

private def position (p : Cylinder (E := E)) : E := (scale p)⁻¹ • (p.2 : E)

private theorem continuous_position : Continuous (position (E := E)) :=
  (continuous_scale.inv₀ fun p ↦ (scale_pos p).ne').smul (continuous_subtype_val.comp continuous_snd)

private theorem norm_position (p : Cylinder (E := E)) :
    ‖position p‖ = ‖(p.2 : E)‖ / scale p := by
  rw [position, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos p).le), div_eq_inv_mul]

private def diskPosition (p : Cylinder (E := E)) : Disk (E := E) :=
  ⟨position p, by
    rw [mem_closedBall, dist_zero_right, norm_position, div_le_iff₀ (scale_pos p), one_mul]
    exact le_max_right _ _⟩

private def sidePoint (p : sideRegion (E := E)) : I × Sphere (E := E) :=
  (⟨time p.1, time_mem p.1⟩, ⟨position p.1, by
    rw [mem_sphere, dist_zero_right, norm_position, div_eq_iff (scale_pos p.1).ne', one_mul]
    exact (max_eq_right p.property).symm⟩)

private theorem continuous_sidePoint : Continuous (sidePoint (E := E)) :=
  ((continuous_time.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_position.comp continuous_subtype_val).subtype_mk _)

/-- A homotopy on the boundary of the closed unit ball extends with the
specified initial map on the ball. The extension agrees at every time on
the entire boundary. -/
theorem closedBall_sphere_homotopyExtension {Y : Type v} [TopologicalSpace Y]
    (f : C(closedBall (0 : E) 1, Y)) (h : C(I × sphere (0 : E) 1, Y))
    (compat : ∀ x : sphere (0 : E) 1,
      h (0, x) = f ⟨x.1, sphere_subset_closedBall x.2⟩) :
    ∃ g : C(I × closedBall (0 : E) 1, Y),
      (∀ x, g (0, x) = f x) ∧
        ∀ (t : I) (x : sphere (0 : E) 1), g (t, ⟨x.1, sphere_subset_closedBall x.2⟩) = h (t, x) := by
  classical
  let g (p : Cylinder (E := E)) :=
    if hp : p ∈ sideRegion then h (sidePoint ⟨p, hp⟩) else f (diskPosition p)
  have hside : ∀ (p : sideRegion (E := E)), g p = h (sidePoint p) := by
    intro p
    exact dite_eq_left p.property
  have hbottom : ∀ (p : Cylinder (E := E)), p ∈ bottomRegion → g p = f (diskPosition p) := by
    intro p hp
    by_cases hs : p ∈ sideRegion
    · rw [show g p = h (sidePoint ⟨p, hs⟩) from hside ⟨p, hs⟩]
      have ht : (sidePoint ⟨p, hs⟩).1 = 0 := Subtype.ext (time_eq_zero hp)
      calc
        _ = h (0, (sidePoint ⟨p, hs⟩).2) := congrArg h (Prod.ext ht rfl)
        _ = _ := compat _
    · exact dite_eq_right hs
  have hnorm : Continuous fun p : Cylinder (E := E) ↦ ‖(p.2 : E)‖ :=
    (continuous_subtype_val.comp continuous_snd).norm
  have hcut : Continuous fun p : Cylinder (E := E) ↦ 1 - (p.1 : ℝ) / 2 :=
    continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
  have hcov : bottomRegion (E := E) ∪ sideRegion = univ :=
    Set.eq_univ_of_forall fun p ↦ le_total ‖(p.2 : E)‖ (1 - (p.1 : ℝ) / 2)
  have hg : Continuous g := by
    have hb : IsClosed (bottomRegion (E := E)) := isClosed_le hnorm hcut
    have hs : IsClosed (sideRegion (E := E)) := isClosed_le hcut hnorm
    rw [← continuousOn_univ, ← hcov, continuousOn_union_iff_of_isClosed hb hs]
    refine ⟨(f.continuous.comp (continuous_position.subtype_mk _)).continuousOn.congr hbottom, ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (h.continuous.comp continuous_sidePoint).congr fun p ↦ (hside p).symm
  refine ⟨⟨g, hg⟩, ?_, ?_⟩
  · intro x
    have hx : ‖(x : E)‖ ≤ 1 := by simpa only [dist_zero_right] using mem_closedBall.mp x.property
    have hp : ((0 : I), x) ∈ bottomRegion := by simpa [bottomRegion] using hx
    have hs : scale ((0 : I), x) = 1 := by simpa [scale] using max_eq_left hx
    exact (hbottom (0, x) hp).trans (congrArg f (Subtype.ext (by simp [diskPosition, position, hs])))
  · intro t x
    let p : Cylinder (E := E) := (t, ⟨x.1, sphere_subset_closedBall x.2⟩)
    have hx : ‖(x : E)‖ = 1 := by simpa only [dist_zero_right] using mem_sphere.mp x.property
    have hc : 1 - (t : ℝ) / 2 ≤ 1 := by linarith [unitInterval.nonneg t]
    have hs : p ∈ sideRegion := by simpa [p, sideRegion, hx] using hc
    have he : scale p = 1 := by simpa [p, scale, hx] using max_eq_right hc
    apply (hside ⟨p, hs⟩).trans
    apply congrArg h
    apply Prod.ext
    · apply Subtype.ext
      change time p = (t : ℝ)
      simp [time, he, p]
    · apply Subtype.ext
      change position p = (x : E)
      simp [position, he, p]

end

end HigherToposTheory
