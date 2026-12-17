import HigherToposTheory.Chapter4.Cofinality

/-!
Import checks for HTT §4.1.1 and Definition 4.1.2.9.
See `Examples/Cofinality.lean` for witnesses.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CofinalityImportTests

example {S T : SSet.{u}} (p : S ⟶ T) :
    HigherToposTheory.IsCofinal p ↔ LeanFormalizations.Quasicategories.IsRightCofinal p :=
  isCofinal_iff_isRightCofinal p

example {X S : SSet.{u}} (p : X ⟶ S) (hp : IsRightFibration p) :
    HigherToposTheory.IsCofinal p ↔ trivialKanFibrations p :=
  isCofinal_iff_trivialKanFibrations_of_isRightFibration hp

example {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsSmooth p ↔ LeanFormalizations.Quasicategories.smoothMaps p :=
  isSmooth_iff_smoothMaps p

end CofinalityImportTests
