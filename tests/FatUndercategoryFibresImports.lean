module

import HigherToposTheory.Chapter4.FatUndercategoryFibres

/-!
Narrow-import witnesses for HTT Corollaries 4.2.1.7 and 4.2.1.8. Run with
`lake env lean -DwarningAsError=true tests/FatUndercategoryFibresImports.lean` after building the
Book.

The module alone exposes both corollaries with the Kan conditions on the fibres and the mapping
spaces. A downstream module reads off the two legs of the fibre comparison with the simp lemmas,
and instance search finds that `Hom^R_C(x, y) ⟶ Hom_C(x, y)` is a monomorphism. This file is
itself a module, so it sees only what the module exports.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace FatUndercategoryFibresImportTests

-- On the total spaces, the fibre comparison followed by the projection to `C` is the projection
-- of `C_{p/}`.
example {K C : SSet.{u}} (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    fatUndercategoryFiberComparison p x ≫ pullback.fst (fatUndercategoryProjection p) x ≫
        fatUndercategoryProjection p =
      pullback.fst (simplicialUndercategoryProjection p) x ≫
        simplicialUndercategoryProjection p := by
  simp

-- The inclusion of the right mapping space into the cylinder fibre is a monomorphism.
example {C : SSet.{u}} (x y : C _⦋0⦌) : Mono (rightMappingSpaceCylinderInclusion x y) :=
  inferInstance

end FatUndercategoryFibresImportTests

/-! Resolve the remaining names to check that the module exports them. -/
example : List Lean.Name := [
  ``HigherToposTheory.fatUndercategoryFiber,
  ``HigherToposTheory.kanComplex_fatUndercategoryFiber,
  ``HigherToposTheory.kanComplex_simplicialUndercategoryFiber,
  ``HigherToposTheory.hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison,
  ``HigherToposTheory.rightMappingSpaceCylinderInclusion_computation,
  ``HigherToposTheory.hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion,
  ``HigherToposTheory.hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions,
  ``HigherToposTheory.rightMappingSpace_kanComplex,
  ``LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex,
  ``LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex,
  ``LeanFormalizations.Quasicategories.leftMappingSpaceToCylinderFiber_computation,
  ``LeanFormalizations.Quasicategories.mono_leftMappingSpaceToCylinderFiber]
