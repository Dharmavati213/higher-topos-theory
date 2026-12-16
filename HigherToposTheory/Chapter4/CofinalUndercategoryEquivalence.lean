module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Cofinal restriction of undercategories is a categorical equivalence

The implication from (1) to (2) of
[HTT Proposition 4.1.1.8, printed p. 226](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=244)
(April 9, 2017), with (2) in the sense of Definition 1.1.5.14
(`SimplicialMap.IsCategoricalEquivalence`).

`HigherToposTheory.Chapter4.CofinalUndercategories` shows that for a cofinal map `v : K' ⟶ K`
and a diagram `p : K ⟶ C` in a quasicategory, restriction `C_{p/} ⟶ C_{pv/}` of Book
undercategories passes the shared test `SSet.categoricalEquivalences`
(`IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict`). Every map in that test is
a categorical equivalence in the sense of Definition 1.1.5.14
(`SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences`, one direction of
Proposition 2.2.5.8). That direction rests on Proposition 2.2.4.1 and comes from
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences`. This module is a leaf, so
`CofinalUndercategories` does not import that proof.

All simplicial sets lie in one universe `u`, as in `CofinalUndercategories`.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **HTT Proposition 4.1.1.8, (1) ⇒ (2).** If `v : K' ⟶ K` is cofinal, then for
every diagram `p : K ⟶ C` in a quasicategory, restriction `C_{p/} ⟶ C_{pv/}` of
Book undercategories is a categorical equivalence in the sense of Definition
1.1.5.14. The map passes the shared test, and every map in the shared test is
such an equivalence (one direction of Proposition 2.2.5.8). -/
theorem IsCofinal.isCategoricalEquivalence_simplicialUndercategoryRestrict
    {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (hv.categoricalEquivalences_simplicialUndercategoryRestrict p)

end HigherToposTheory
