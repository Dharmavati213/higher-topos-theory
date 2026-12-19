module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Type

/-!
# Compact sets

[HTT Example 5.3.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=413),
April 2017 edition, printed p. 395. A set is compact in the ordinary category of
sets if and only if it is finite. For `X : Type u`, the compactness test uses
filtered diagram shapes small in universe `u`.

Mathlib's `CategoryTheory.Types.isCardinalPresentable_iff` supplies the more
general regular-cardinal result. Its proof factors the identity through the
colimit cocone of small subsets, whose legs are the inclusions. In the other
direction it lifts functions and detects their equality at common stages of
filtered colimits. The specialization uses the ordinary covariant
corepresentable `coyoneda.obj (op X)`.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace HigherToposTheory

/-- A type is finitely presentable in the category of types if and only if it is finite. -/
theorem isFinitelyPresentable_type_iff_finite (X : Type u) :
    IsFinitelyPresentable.{u} X ↔ Finite X := by
  let := Cardinal.fact_isRegular_aleph0.{u}
  exact (Types.isCardinalPresentable_iff Cardinal.aleph0).trans (hasCardinalLT_aleph0_iff X)

/-- HTT Example 5.3.4.1. The covariant hom functor of a set preserves filtered colimits
if and only if the set is finite. -/
theorem preservesFilteredColimits_coyoneda_type_iff_finite (X : Type u) :
    PreservesFilteredColimits (coyoneda.obj (op X)) ↔ Finite X :=
  isFinitelyPresentable_iff_preservesFilteredColimits.symm.trans
    (isFinitelyPresentable_type_iff_finite X)

end HigherToposTheory
