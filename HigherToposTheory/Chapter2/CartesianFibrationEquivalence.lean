module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CartesianFibrationEquivalence

/-!
# Categorical equivalences of Cartesian fibrations

[HTT Corollary 2.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=150),
April 9, 2017, printed p. 132. A Cartesian fibration of quasicategories is a
categorical equivalence exactly when it is a trivial fibration.
-/

public section

open CategoryTheory SSet
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- HTT Corollary 2.4.4.6. The source quasicategory follows from inner fibrancy over `D`. -/
theorem isCategoricalEquivalence_iff_trivialKanFibrations_of_isCartesianFibration
    {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) (hp : IsCartesianFibration p) :
    SimplicialMap.IsCategoricalEquivalence p ↔ trivialKanFibrations p := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    trivialKanFibrations_eq_rlp_monomorphisms]
  exact LeanFormalizations.Quasicategories.categoricalEquivalences_iff_rlp_monomorphisms_of_cartesianFibrations
    p ((isCartesianFibration_iff_shared p).1 hp)

end HigherToposTheory
