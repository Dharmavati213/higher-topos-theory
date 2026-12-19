module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Cardinal-power bounds at `ℵ₀` and at inaccessible cardinals

[HTT Remark A.2.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=837),
April 2017 edition, printed p. 819. Both assertions use the power condition
from Definition A.2.6.3, which permits equal cardinals.
-/

public section

open Cardinal

namespace HigherToposTheory

universe u

/-- Every infinite regular cardinal satisfies the HTT power condition with `ℵ₀`
as the exponent bound. -/
theorem cardinalPower_lt_of_lt_aleph0 {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∀ a < κ, ∀ b < ℵ₀, a ^ b < κ := by
  intro a ha b hb
  rcases lt_or_ge a ℵ₀ with ha' | ha'
  · exact (Cardinal.power_lt_aleph0 ha' hb).trans_le hκ.aleph0_le
  · exact (Cardinal.pow_le ha' hb).trans_lt ha

/-- An uncountable regular cardinal satisfies the HTT power condition with both
bounds equal to itself exactly when it is strongly inaccessible. -/
theorem cardinalPower_lt_iff_isInaccessible {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hreg : κ.IsRegular) : (∀ a < κ, ∀ b < κ, a ^ b < κ) ↔ κ.IsInaccessible := by
  constructor
  · intro h
    have htwo : (2 : Cardinal.{u}) < ℵ₀ := Cardinal.natCast_lt_aleph0 (n := 2)
    have hstrong : κ.IsStrongLimit := by
      refine ⟨(Cardinal.aleph0_pos.trans hκ).ne', ?_⟩
      intro b hb
      exact h 2 (htwo.trans hκ) b hb
    exact Cardinal.isInaccessible_def.mpr ⟨hκ, hreg, hstrong⟩
  · intro h a ha b hb
    let c := max ℵ₀ (max a b)
    have hc : c < κ := max_lt hκ (max_lt ha hb)
    have hωc : ℵ₀ ≤ c := le_max_left _ _
    have ha' : a ≤ c := (le_max_left a b).trans (le_max_right _ _)
    have hb' : b ≤ c := (le_max_right a b).trans (le_max_right _ _)
    calc
      a ^ b ≤ c ^ b := Cardinal.power_le_power_right ha'
      _ ≤ c ^ c := Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hωc).ne' hb'
      _ = 2 ^ c := Cardinal.power_self_eq hωc
      _ < κ := h.isStrongPrelimit hc

end HigherToposTheory
