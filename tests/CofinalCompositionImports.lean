import HigherToposTheory.Chapter4.CofinalComposition

/-!
Import checks for HTT Proposition 4.1.1.3(2) and Corollaries
4.1.1.13 and 4.1.2.2.
See `Examples/CofinalComposition.lean` for witnesses.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CofinalCompositionImportTests

example {K K' K'' : SSet.{u}} {f : K ⟶ K'} (hf : HigherToposTheory.IsCofinal f)
    (g : K' ⟶ K'') :
    LeanFormalizations.Quasicategories.IsRightCofinal (f ≫ g) ↔
      LeanFormalizations.Quasicategories.IsRightCofinal g := by
  rw [← isCofinal_iff_isRightCofinal, ← isCofinal_iff_isRightCofinal]
  exact isCofinal_comp_iff hf g

end CofinalCompositionImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isCofinal_comp_iff,
  ``HigherToposTheory.IsCofinal.whiskerLeft]
