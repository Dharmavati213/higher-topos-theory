module

import HigherToposTheory.Chapter4.FatUndercategory

/-!
Narrow-import witnesses for the fat undercategory and HTT Proposition 4.2.1.6. Run with
`lake env lean -DwarningAsError=true tests/FatUndercategoryImports.lean` after building the Book.

The module alone exposes the fat join under its left factor and the simplices of the fat
undercategory, which are maps under the diagram from the fat join with a standard simplex. A
downstream module reads off the map of a simplex with the simp lemmas.
Instance search finds that the map out of the fat joined pushout is a monomorphism. This file
is itself a module, so it sees only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace FatUndercategoryImportTests

noncomputable section

-- The fat join under its left factor and the simplices of `C^{p/}` unfold.
example (K Y : SSet.{u}) : (fatJoinUnderLeft K).obj Y = Under.mk (fatJoinInl K Y) := rfl

example {K C : SSet.{u}} (p : K ⟶ C) (n : SimplexCategory) :
    (fatUndercategory p).obj (op n) =
      ((fatJoinUnderLeft K).obj (stdSimplex.obj n) ⟶ Under.mk p) := rfl

-- A downstream module computes the extension of a face or degeneracy of a simplex.
example {K C : SSet.{u}} (p : K ⟶ C) {m n : SimplexCategory} (θ : m ⟶ n)
    (x : (fatUndercategory p).obj (op n)) :
    (fatUndercategorySimplexEquiv p m ((fatUndercategory p).map θ.op x)).val =
      fatJoin.map (𝟙 K) (stdSimplex.map θ) ≫
        Under.Hom.right (f := (fatJoinUnderLeft K).obj (stdSimplex.obj n)) (g := Under.mk p) x := by
  rw [fatUndercategorySimplexEquiv_naturality, fatUndercategorySimplexEquiv_apply]

-- The monomorphism instance for the fat joined pushout of a boundary and a horn is visible.
example (m n : ℕ) (i : Fin (n + 2)) :
    Mono (fatJoinPushoutMap (boundary.{u} m).ι (horn.{u} (n + 1) i).ι) :=
  inferInstance

end

end FatUndercategoryImportTests

/-! Resolve the remaining names to check that the module exports them. -/
example : List Lean.Name := [
  ``HigherToposTheory.fatJoinUnderLeft_preservesColimitsOfShape,
  ``HigherToposTheory.fatUndercategorySimplexEquiv,
  ``HigherToposTheory.fatUndercategorySimplexEquiv_symm_apply,
  ``HigherToposTheory.fatUndercategoryHomEquiv,
  ``HigherToposTheory.fatUndercategoryHomEquiv_naturality,
  ``HigherToposTheory.fatUndercategoryHomEquiv_stdSimplex,
  ``HigherToposTheory.fatUndercategoryProjection,
  ``HigherToposTheory.fatUndercategoryProjection_homEquiv,
  ``HigherToposTheory.fatUndercategoryComparison,
  ``HigherToposTheory.fatUndercategoryHomEquiv_comparison,
  ``HigherToposTheory.fatUndercategoryComparison_projection,
  ``HigherToposTheory.fatUndercategoryChange,
  ``HigherToposTheory.fatUndercategoryHomEquiv_change,
  ``HigherToposTheory.fatUndercategoryChange_projection,
  ``HigherToposTheory.relativeFatUndercategory,
  ``HigherToposTheory.fatUndercategoryRelativeComparison,
  ``HigherToposTheory.fatUndercategoryRelativeComparison_fst,
  ``HigherToposTheory.fatUndercategoryRelativeComparison_snd,
  ``HigherToposTheory.relativeFatUndercategory_lift,
  ``HigherToposTheory.mono_fatJoinPushoutMap,
  ``HigherToposTheory.categoricalEquivalences_fatJoinPushoutMap,
  ``HigherToposTheory.categoricalAnodyneExtensions_fatJoinPushoutMap,
  ``HigherToposTheory.isLeftFibration_fatUndercategoryRelativeComparison,
  ``HigherToposTheory.isLeftFibration_fatUndercategoryRelativeComparison_of_hasLiftingProperty,
  ``HigherToposTheory.isIso_fatUndercategoryProjection_of_isInitial,
  ``HigherToposTheory.isLeftFibration_fatUndercategoryProjection,
  ``HigherToposTheory.quasicategory_fatUndercategory,
  ``HigherToposTheory.fatUndercategoryPointHomEquiv,
  ``HigherToposTheory.fatUndercategoryPointHomEquiv_naturality,
  ``HigherToposTheory.fatUndercategoryPointIso,
  ``HigherToposTheory.comp_fatUndercategoryPointIso_hom,
  ``HigherToposTheory.fatUndercategoryPointIso_hom_target]
