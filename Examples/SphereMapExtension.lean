module

import HigherToposTheory.Chapter7.SphereMapExtension
import Mathlib.Analysis.Normed.Module.Convex

open HigherToposTheory.SphereMapExtension Metric Set

namespace SphereMapExtensionExamples

noncomputable section

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def pole : sphere (0 : E1) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

private def antipole : sphere (0 : E1) 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩

/-- A map from a preconnected space to `S⁰` cannot take both values. -/
private theorem not_both {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    (g : C(P, sphere (0 : E1) 1)) {a b : P} (ha : g a = pole) (hb : g b = antipole) : False := by
  let φ : P → ℝ := fun y ↦ (g y : E1) 0
  have hφ : Continuous φ := by fun_prop
  have hI := (isPreconnected_range hφ).Icc_subset (a := -1) (b := 1)
    ⟨b, by simp [φ, hb, antipole]⟩ ⟨a, by simp [φ, ha, pole]⟩
  obtain ⟨y, hy⟩ := hI (show (0 : ℝ) ∈ Icc (-1) 1 from ⟨by norm_num, by norm_num⟩)
  have hn := mem_sphere_zero_iff_norm.1 (g y).2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hn
  have h0 : (g y : E1) 0 = 0 := hy
  rw [h0] at hn
  norm_num at hn

-- The bound `k ≤ m` cannot be dropped: for `k = 1` and `m = 0`, the identity of `S⁰` does not
-- extend over the interval `D¹`.
example : ¬ ∃ g : C(closedBall (0 : E1) 1, sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1),
    ∀ v : sphere (0 : E1) 1, g ⟨v, sphere_subset_closedBall v.2⟩ = v := by
  rintro ⟨g, hg⟩
  have : PreconnectedSpace (closedBall (0 : E1) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E1) 1).isPreconnected
  exact not_both g (hg pole) (hg antipole)

-- In the neighbourhood extension the neighbourhood cannot be the whole space: the identity of
-- the closed subset `S⁰` of the normal space `ℝ¹` extends to an open neighbourhood, but not to
-- `ℝ¹`.
example : (∃ V : Set E1, IsOpen V ∧ ∃ hV : sphere (0 : E1) 1 ⊆ V,
      ∃ H : C(V, sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1),
        ∀ c : sphere (0 : E1) 1, H ⟨c, hV c.2⟩ = c) ∧
    ¬ ∃ H : C(E1, sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1), ∀ c : sphere (0 : E1) 1,
      H c = c := by
  refine ⟨exists_isOpen_extension isClosed_sphere (ContinuousMap.id _), ?_⟩
  rintro ⟨H, hH⟩
  exact not_both H (hH pole) (hH antipole)

end

end SphereMapExtensionExamples
