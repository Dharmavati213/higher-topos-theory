module

public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# Equivalences of minimal ∞-categories

[HTT Proposition 2.3.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=121)
(April 2017, printed p. 103) for the categorical-equivalence predicate of Definition 1.1.5.14.
-/

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory

/-- A categorical equivalence of minimal ∞-categories is an isomorphism of simplicial sets. -/
theorem IsMinimalQuasicategory.isIso_of_isCategoricalEquivalence {C D : SSet.{u}}
    (hC : IsMinimalQuasicategory C) (hD : IsMinimalQuasicategory D) {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) : IsIso f :=
  hC.isIso_of_categoricalEquivalences hD hf.categoricalEquivalences

end HigherToposTheory
