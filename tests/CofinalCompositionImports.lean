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

-- Proposition 4.1.1.3(2): composition and one-sided cancellation, with the
-- shared theorem as the underlying statement.
example {K K' K'' : SSet.{u}} {f : K ⟶ K'} (hf : HigherToposTheory.IsCofinal f)
    (g : K' ⟶ K'') :
    HigherToposTheory.IsCofinal (f ≫ g) ↔ HigherToposTheory.IsCofinal g :=
  isCofinal_comp_iff hf g

example {K K' K'' : SSet.{u}} {f : K ⟶ K'} (hf : HigherToposTheory.IsCofinal f)
    (g : K' ⟶ K'') :
    LeanFormalizations.Quasicategories.IsRightCofinal (f ≫ g) ↔
      LeanFormalizations.Quasicategories.IsRightCofinal g := by
  rw [← isCofinal_iff_isRightCofinal, ← isCofinal_iff_isRightCofinal]
  exact isCofinal_comp_iff hf g

-- Corollary 4.1.1.13 for an arbitrary factor K.
example {S S' : SSet.{u}} (p : S ⟶ S') (hp : HigherToposTheory.IsCofinal p) (K : SSet.{u}) :
    HigherToposTheory.IsCofinal (K ◁ p) :=
  hp.whiskerLeft K

end CofinalCompositionImportTests
