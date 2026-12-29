module

import HigherToposTheory

open Cardinal HigherToposTheory

/-- The Book root exports both parts of the remark. -/
example : List Lean.Name := [
  ``cardinalPower_lt_of_lt_aleph0,
  ``cardinalPower_lt_iff_isInaccessible
]

/-- The inaccessible criterion applies through the root import at the cardinal
of the universe of small types. -/
example : (2 : Cardinal.{1}) ^ ℵ₀ < Cardinal.univ.{0, 1} :=
  (cardinalPower_lt_iff_isInaccessible Cardinal.aleph0_lt_univ
    Cardinal.IsInaccessible.univ.isRegular).mpr Cardinal.IsInaccessible.univ
    2 ((Cardinal.natCast_lt_aleph0 (n := 2)).trans Cardinal.aleph0_lt_univ)
    ℵ₀ Cardinal.aleph0_lt_univ
