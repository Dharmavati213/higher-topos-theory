module

import HigherToposTheory.Chapter2.CartesianCriterionCounterexample
import HigherToposTheory.Chapter2.NerveCartesianFibrations

/-!
The test checks the obstructing factorization on the actual finite posets and
the corresponding non-Cartesian edge of the nerve map.
-/

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.CartesianCriterionCounterexample
open scoped Simplicial

local instance : SmallCategory (Fin 2 × Fin 2) := Preorder.smallCategory _

private abbrev F := forgetMiddle.monotone.functor

example : bottom 1 0 ≤ top 1 ∧ forgetMiddle (bottom 1 0) ≤ forgetMiddle (top 0) ∧
    ¬ bottom 1 0 ≤ top 0 := by decide

example :
    ¬ IsCartesianEdge (nerveMap F)
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : top 0 ≤ top 1)))) := by
  intro h
  let e : top 0 ⟶ top 1 := homOfLE (by decide)
  let g : F.obj (bottom 1 0) ⟶ F.obj (top 0) := homOfLE (by decide)
  let a : bottom 1 0 ⟶ top 1 := homOfLE (by decide)
  have hcart : F.IsStronglyCartesian (F.map e) e :=
    (isCartesianEdge_nerveMap_iff_isStronglyCartesian F e).1 h
  let comp := @CategoryStruct.comp _ (Preorder.smallCategory (Fin 2 × Fin 2)).toCategoryStruct
    _ _ _ g (F.map e)
  have hLift : F.IsHomLift comp a := by
    rw [show comp = F.map a from Subsingleton.elim _ _]
    exact IsHomLift.map F a
  obtain ⟨factor, _, _⟩ := hcart.universal_property' g a
  exact (by decide : ¬ bottom 1 0 ≤ top 0) (leOfHom factor)
