module

public import HigherToposTheory.Chapter2.CovariantModelStructure
public import HigherToposTheory.Chapter2.RelativeLeftConePushouts

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# Pushouts of covariant equivalences

In step (2) of [HTT Proposition 2.1.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=87)
(April 9, 2017, printed pp. 69–70), the relative left cones of a pushout
square over `S` form a pushout square, and the cone map of a cofibration is
monic. Categorical equivalences are preserved by this cobase change.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

/-- HTT Proposition 2.1.4.7, step (2). In the slice over a simplicial set,
the pushout of a covariant equivalence along a covariant cofibration is a
covariant equivalence. -/
theorem covariantHEquivalences_of_isPushout_of_covariantCofibration
    {S : SSet.{u}} {X Y X' Y' : Over S}
    {j : X ⟶ Y} {i : X ⟶ X'} {i' : Y ⟶ Y'} {j' : X' ⟶ Y'}
    (po : IsPushout j i i' j') (hj : covariantHEquivalences S j)
    (hi : covariantCofibrations S i) : covariantHEquivalences S j' := by
  let : Mono i.left := (covariantCofibrations_iff i).1 hi
  have hiCone := mono_simplicialRelativeLeftConeMap i.left i.w
  have poCone := isPushout_simplicialRelativeLeftConeFunctor po
  simp only [simplicialRelativeLeftConeFunctor_map] at poCone
  rw [covariantHEquivalences_iff] at hj ⊢
  exact .of_categoricalEquivalences _
    (@SSet.categoricalEquivalences_of_isPushout_of_mono _ _ _ _ _ _ _ _
      poCone hj.categoricalEquivalences hiCone)

end HigherToposTheory
