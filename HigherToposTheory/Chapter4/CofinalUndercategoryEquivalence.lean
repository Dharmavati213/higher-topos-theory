module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Cofinal restriction of undercategories

The implications from (1) to (2) and from (1) to (3) of
[HTT Proposition 4.1.1.8, printed p. 226](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=244)
(April 9, 2017), with (2) in the sense of Definition 1.1.5.14
(`SimplicialMap.IsCategoricalEquivalence`) and (3) for colimits in the sense of
Definition 1.2.13.4, initial objects of undercategories in the sense of the dual of
Definition 1.2.12.1 (`SimplicialMap.IsHInitial`).

`HigherToposTheory.Chapter4.CofinalUndercategories` shows that for a cofinal map `v : K' ⟶ K`
and a diagram `p : K ⟶ C` in a quasicategory, restriction `C_{p/} ⟶ C_{pv/}` of Book
undercategories passes the shared test `SSet.categoricalEquivalences`
(`IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict`). Every map in that test is
a categorical equivalence in the sense of Definition 1.1.5.14
(`SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences`, one direction of
Proposition 2.2.5.8). That direction rests on Proposition 2.2.4.1 and comes from
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences`. This module is a leaf, so
`CofinalUndercategories` does not import that proof.

`CofinalUndercategories` also shows that a vertex of `C_{p/}` is strongly initial exactly when
its restriction to `C_{pv/}` is (`IsCofinal.isInitial_simplicialUndercategoryRestrict_iff`). Both
undercategories are quasicategories, so by the dual of Corollary 1.2.12.5
(`SimplicialMap.isHInitial_iff_isInitial`, from `HigherToposTheory.Chapter4.InitialObjectDuality`)
the same holds for H-initial vertices
(`IsCofinal.isHInitial_simplicialUndercategoryRestrict_iff`). That corollary also rests on
Proposition 2.2.4.1.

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

/-- **HTT Proposition 4.1.1.8, (1) ⇒ (3)**, for colimits in the sense of Definition 1.2.13.4. If
`v : K' ⟶ K` is cofinal and `p : K ⟶ C` is a diagram in a quasicategory, then a vertex of
`C_{p/}` is initial in the sense of the dual of Definition 1.2.12.1 exactly when its restriction
along `v`, a vertex of `C_{pv/}`, is. Both undercategories are quasicategories, so this is
`IsCofinal.isInitial_simplicialUndercategoryRestrict_iff` through the dual of
Corollary 1.2.12.5. -/
theorem IsCofinal.isHInitial_simplicialUndercategoryRestrict_iff
    {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial c ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)).app _ c) := by
  have := quasicategory_simplicialUndercategory p
  have := quasicategory_simplicialUndercategory (v ≫ p)
  rw [SimplicialMap.isHInitial_iff_isInitial, SimplicialMap.isHInitial_iff_isInitial]
  exact hv.isInitial_simplicialUndercategoryRestrict_iff p c

end HigherToposTheory
