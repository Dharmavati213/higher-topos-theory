module

import HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence

/-!
Import checks for the implications from (1) to (2) and from (1) to (3) of HTT
Proposition 4.1.1.8, with (2) in the sense of Definition 1.1.5.14 and (3) for initial objects in
the sense of the dual of Definition 1.2.12.1.
See `Examples/CofinalUndercategoryEquivalence.lean` for witnesses.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CofinalUndercategoryEquivalenceImportTests

example {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)) :=
  hv.isCategoricalEquivalence_simplicialUndercategoryRestrict p

example {K' K C : SSet.{u}} [C.Quasicategory] {v : K' ⟶ K} (hv : IsCofinal v) (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial c ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)).app _ c) :=
  hv.isHInitial_simplicialUndercategoryRestrict_iff p c

end CofinalUndercategoryEquivalenceImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``IsCofinal.isCategoricalEquivalence_simplicialUndercategoryRestrict,
  ``IsCofinal.isHInitial_simplicialUndercategoryRestrict_iff]
