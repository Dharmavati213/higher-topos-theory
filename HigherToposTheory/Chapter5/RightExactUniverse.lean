module

public import HigherToposTheory.Chapter5.RightExact
import LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Universe invariance of κ-right exactness

The point-overcategory criterion of HTT Proposition 5.3.2.5 compares
the tests in Definition 5.3.2.1 across an enlargement of the simplicial universe.
The cardinal may lie in a separate universe.
-/

public section

open CategoryTheory

universe u v w

namespace HigherToposTheory

/-- A simplicial universe lift preserves and reflects κ-right exactness.
The lifted predicate tests every right fibration in the larger universe. -/
theorem isKappaRightExact_ulift_iff {A B : SSet.{u}} (f : A ⟶ B) (κ : Cardinal.{w}) :
    IsKappaRightExact ((SSet.uliftFunctor.{v, u}).map f) κ ↔ IsKappaRightExact f κ :=
  (isKappaRightExact_iff_shared _ _).trans
    ((LeanFormalizations.Quasicategories.isKappaRightExact_ulift_iff f κ).trans
      (isKappaRightExact_iff_shared f κ).symm)

end HigherToposTheory
