module

public import HigherToposTheory.Chapter2.SliceEquivalences
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# Categorical equivalences on the actual slices

[HTT Proposition 1.2.9.3 and Remark 1.2.9.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
(April 2017, p. 43). Postcomposition by a categorical equivalence
between quasicategories induces categorical equivalences of both slices.
The source of each diagram may be any simplicial set.

The slice comparisons use the existing restriction-test results.
HTT Proposition 2.2.5.8 converts the ambient hypothesis to that test
and converts the result back to the Book predicate.
-/

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory.SimplicialMap.IsCategoricalEquivalence

/-- The postcomposition map on overcategories preserves categorical equivalences
of quasicategories. -/
theorem simplicialOvercategoryPostcomp
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : IsCategoricalEquivalence q) (p : K ⟶ C) :
    IsCategoricalEquivalence (HigherToposTheory.simplicialOvercategoryPostcomp p q) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_simplicialOvercategoryPostcomp
    p q hq.categoricalEquivalences)

/-- The dual result for the undercategory comparison of the same diagram shape. -/
theorem simplicialUndercategoryChange
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ D} (hq : IsCategoricalEquivalence q) (p : K ⟶ C) :
    IsCategoricalEquivalence
      (HigherToposTheory.simplicialUndercategoryChange
        (r := p ≫ q) p (𝟙 K) q (Category.id_comp _)) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_simplicialUndercategoryChange
    p q hq.categoricalEquivalences)

end HigherToposTheory.SimplicialMap.IsCategoricalEquivalence
