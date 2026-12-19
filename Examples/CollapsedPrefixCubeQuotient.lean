module

import HigherToposTheory.Chapter5.CollapsedPrefixCubeQuotient
import Mathlib.Tactic.NormNum

/-! The zero-dimensional quotient and two distinct behaviors of square fibers. -/

open HigherToposTheory HigherToposTheory.CollapsedPrefixCube
open scoped unitInterval

example (x : Fin 0 → I) :
    (quotientHomeomorph 0 (Quotient.mk (setoid 0) x)).weights 0 = 1 := by
  simp

example : IsEmpty (Quotient (boundarySetoid 0)) := by
  refine ⟨fun q => Quotient.inductionOn q fun x => ?_⟩
  obtain ⟨i, _⟩ := x.property
  exact i.elim0

example : IsEmpty (simplexBoundary 0) := by
  refine ⟨fun w => ?_⟩
  obtain ⟨i, hi⟩ := w.property
  have ht := w.val.total_of_fintype
  rw [Fin.sum_univ_one] at ht
  rw [Fin.eq_zero i, ht] at hi
  exact one_ne_zero hi

private def point (a b : I) : Fin 2 → I :=
  Fin.cons a (fun _ : Fin 1 => b)

private theorem point_first (a b : I) : point a b 0 = a := by
  unfold point
  rfl

private theorem point_last (a b : I) : point a b (Fin.last 1) = b := by
  unfold point
  rfl

/-- With the second coordinate saturated, the entire first coordinate is forgotten. -/
example : Quotient.mk (setoid 2) (point 0 1) = Quotient.mk (setoid 2) (point 1 1) := by
  apply Quotient.sound
  apply (setoid_rel_iff _ _).mpr
  unfold CollapsedPrefixCube.Rel
  right
  refine ⟨Fin.last 1, point_last _ _, fun i hi => ?_⟩
  have h : i = Fin.last 1 := le_antisymm (Fin.le_last i) hi
  rw [h, point_last, point_last]

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- At an interior second coordinate, the same change in the first coordinate survives. -/
example : Quotient.mk (setoid 2) (point 0 half) ≠ Quotient.mk (setoid 2) (point 1 half) := by
  intro h
  have hr : CollapsedPrefixCube.Rel (point 0 half) (point 1 half) := (setoid_rel_iff _ _).mp (Quotient.exact h)
  have h01 : (0 : I) ≠ 1 := by
    intro h
    have h' : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at h'
  unfold CollapsedPrefixCube.Rel at hr
  rcases hr with e | ⟨j, hj, _⟩
  · apply h01
    simpa only [point_first] using congrFun e 0
  · refine Fin.lastCases (motive := fun j => point 0 half j = 1 → False) ?_ (fun i => ?_) j hj
    · rw [point_last]
      intro h
      have h' : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
      norm_num at h'
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      change point 0 half 0 = 1 → False
      rw [point_first]
      exact h01
