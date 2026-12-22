module

import HigherToposTheory.Chapter5.TrivialFibrationContinuity

/-!
The module on continuity along trivial Kan fibrations is enough to compare two functors on the two
targets of a pair of trivial Kan fibrations with the same source. This is the form in which sheaves
and `K`-sheaves are compared.
-/

open CategoryTheory HigherToposTheory SSet

universe u v w

example {E D D' C : SSet.{u}} [E.Quasicategory] [D.Quasicategory] [D'.Quasicategory]
    {r : E ⟶ D} {r' : E ⟶ D'} (hr : trivialKanFibrations r) (hr' : trivialKanFibrations r')
    {G : D ⟶ C} {G' : D' ⟶ C} (h : r ≫ G = r' ≫ G') {κ : Cardinal.{v}} :
    IsSmallKappaContinuous.{u, v, w} G κ ↔ IsSmallKappaContinuous.{u, v, w} G' κ := by
  rw [← isSmallKappaContinuous_comp_iff_of_trivialKanFibrations hr, h,
    isSmallKappaContinuous_comp_iff_of_trivialKanFibrations hr']
