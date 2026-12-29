module

import HigherToposTheory.Chapter4.FatUndercategoryEquivalence

/-!
Narrow-import witnesses for HTT Proposition 4.2.1.5. Run with
`lake env lean -DwarningAsError=true tests/FatUndercategoryEquivalenceImports.lean` after building
the Book.

The module alone exposes the proposition in both senses and the colimit clause after it, with the
definitions they mention: the two undercategories, the comparison, and initial vertices in the
sense of the dual of Definition 1.2.12.1. A downstream module combines the proposition with the
vertex case of `C^{p/}`. This file is itself a module, so it sees only what the module exports.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace FatUndercategoryEquivalenceImportTests

-- Composing with the vertex-case isomorphism keeps a categorical equivalence.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[0] : SSet.{u}) ⟶ C) :
    categoricalEquivalences (fatUndercategoryComparison p ≫ (fatUndercategoryPointIso p).hom) :=
  MorphismProperty.comp_mem _ _ _ (categoricalEquivalences_fatUndercategoryComparison p)
    (MorphismProperty.of_isIso _ _)

end FatUndercategoryEquivalenceImportTests

/-! Resolve the remaining names to check that the module exports them. -/
example : List Lean.Name := [
  ``HigherToposTheory.isCategoricalEquivalence_fatUndercategoryComparison,
  ``HigherToposTheory.isHInitial_fatUndercategoryComparison_iff,
  ``HigherToposTheory.exists_isHInitial_simplicialUndercategory_iff]
