module

public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Filtered ∞-categories with a final object

[HTT Remark 5.3.1.17, printed p. 386](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=404)
(April 9, 2017): an ∞-category with a final object is `κ`-filtered for every regular cardinal
`κ`. Here "final" is Definition 1.2.12.1: final in the H-enriched homotopy category
(`SimplicialMap.IsHFinal`).

`HigherToposTheory.Chapter5.Filtered` proves the remark for a strongly final vertex in the sense
of Definition 1.2.12.3 (`isKappaFiltered_of_isFinal`). In a quasicategory an H-final vertex is
strongly final by Corollary 1.2.12.5 (`SimplicialMap.isHFinal_iff_isFinal`). That corollary rests
on Proposition 2.2.4.1 and comes from
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences`. This module is a leaf, so
`Filtered` does not import that proof. The set-theoretic scope of `κ` and of the diagram shapes is
that of `Filtered`.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- **HTT Remark 5.3.1.17.** An ∞-category with a final object in the sense of
Definition 1.2.12.1 is `κ`-filtered for every regular cardinal `κ`. In a
quasicategory such a vertex is strongly final by Corollary 1.2.12.5
(`SimplicialMap.isHFinal_iff_isFinal`), so `isKappaFiltered_of_isFinal` applies. -/
theorem isKappaFiltered_of_isHFinal {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (y : C _⦋0⦌) (hy : SimplicialMap.IsHFinal y) :
    IsKappaFiltered C κ :=
  isKappaFiltered_of_isFinal hκ y ((SimplicialMap.isHFinal_iff_isFinal y).1 hy)

end HigherToposTheory
