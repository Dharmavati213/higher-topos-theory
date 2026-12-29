import HigherToposTheory.Chapter4.CofinalUndercategories

/-!
Import checks for HTT Proposition 4.1.1.7 and the implications
(1) ⇒ (2) and (1) ⇒ (3) of Proposition 4.1.1.8.
See `Examples/CofinalEdgeRestriction.lean` for witnesses.
-/

open CategoryTheory Limits HigherToposTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsInitial)
open scoped Simplicial

universe u

namespace CofinalUndercategoriesImportTests

-- Restriction along a trivial Kan fibration, a public step of both proofs.
example {Y K C : SSet.{u}} [C.Quasicategory] {g : Y ⟶ K} (hg : trivialKanFibrations g)
    (p : K ⟶ C) (x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict p g (SSet.const x)) :=
  hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRestrict_of_trivialKanFibrations hg p _

example {Y K C : SSet.{u}} [C.Quasicategory] {g : Y ⟶ K} (hg : trivialKanFibrations g)
    (p : K ⟶ C) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := g ≫ p) p g (𝟙 C) (by simp)) :=
  categoricalEquivalences_simplicialUndercategoryRestrict_of_trivialKanFibrations hg p

end CofinalUndercategoriesImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict]
