module

import HigherToposTheory

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

example {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) (hi : IsInitial C t) :
    ∃ z : (finalSourceArrows C : SSet.{u}) _⦋0⦌,
      z.val = constFunctorVertex Δ[1] t ∧ IsInitial _ z ∧ IsFinal _ z ∧
      SimplicialMap.IsCategoricalEquivalence
        ((finalSourceArrows C).ι ≫ arrowEndpoint C 1) :=
  ⟨finalSourceIdentity ht, finalSourceIdentity_val ht, (finalSourceIdentity_isZero ht).1,
    (finalSourceIdentity_isZero ht).2, isCategoricalEquivalence_finalSourceArrowsTarget ht hi⟩
