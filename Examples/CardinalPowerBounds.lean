module

import HigherToposTheory.Chapter5.CardinalPowerBounds

/-! Concrete instances of the two cardinal-power criteria in HTT Remark A.2.6.4. -/

open Cardinal HigherToposTheory

universe u

/-- At `κ = ℵ₀`, both bounds in the first assertion may be equal. -/
example : (2 : Cardinal.{u}) ^ (3 : Cardinal.{u}) < ℵ₀ :=
  cardinalPower_lt_of_lt_aleph0 Cardinal.isRegular_aleph0
    2 (Cardinal.natCast_lt_aleph0 (n := 2)) 3 (Cardinal.natCast_lt_aleph0 (n := 3))

/-- A finite exponent also works with a countably infinite base below `ℵ₁`. -/
example : ℵ₀ ^ (3 : Cardinal.{u}) < ℵ₁ :=
  cardinalPower_lt_of_lt_aleph0 Cardinal.isRegular_aleph_one
    ℵ₀ Cardinal.aleph0_lt_aleph_one 3 (Cardinal.natCast_lt_aleph0 (n := 3))

/-- The smaller universe's cardinal gives a strongly inaccessible example
with an infinite base and an infinite exponent. -/
example : ℵ₀ ^ ℵ₀ < Cardinal.univ.{u, u + 1} :=
  (cardinalPower_lt_iff_isInaccessible Cardinal.aleph0_lt_univ
    Cardinal.IsInaccessible.univ.isRegular).mpr Cardinal.IsInaccessible.univ
    ℵ₀ Cardinal.aleph0_lt_univ ℵ₀ Cardinal.aleph0_lt_univ
