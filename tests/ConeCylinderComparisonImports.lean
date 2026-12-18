module

import HigherToposTheory.Chapter5.ConeCylinderComparison

/-!
Narrow-import witnesses for the comparison `K ⊗ (B ⋆ Δ⁰) ⟶ (K ⊗ B) ⋆ Δ⁰`, infrastructure for
HTT Proposition 5.3.1.22. Run with
`lake env lean -DwarningAsError=true tests/ConeCylinderComparisonImports.lean` after building
the Book.

The module alone supplies the comparison, the cylinder collapse, the fiber-product lift into
`(X₁ ⊗ X₂) ⋆ Y` and their equations. This file is itself a module, so it sees only what the
module exports.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherToposTheory SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace ConeCylinderComparisonImportTests

noncomputable example (K B : SSet.{u}) :
    K ⊗ simplicialJoin B (Δ[0] : SSet.{u}) ⟶ simplicialJoin (K ⊗ B) (Δ[0] : SSet.{u}) :=
  coneCylinderComparison K B

example {T X₁ X₂ Y : SSet.{u}} {f g : T ⟶ simplicialJoin (X₁ ⊗ X₂) Y}
    (h₁ : f ≫ simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y) =
      g ≫ simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y))
    (h₂ : f ≫ simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y) =
      g ≫ simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y)) : f = g :=
  simplicialJoin_prod_hom_ext h₁ h₂

end ConeCylinderComparisonImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``simplicialJoinInl_simplicialRightConeCoordinate,
  ``simplicialJoinInr_simplicialRightConeCoordinate,
  ``simplicialRightConeCoordinate_naturality,
  ``simplicialRightConeCoordinate_point,
  ``coneCylinderCollapse_naturality,
  ``leftCylinderEndpoint_zero_coneCylinderCollapse,
  ``leftCylinderEndpoint_one_coneCylinderCollapse,
  ``simplicialJoinProdLift,
  ``simplicialJoinProdLift_fst,
  ``simplicialJoinProdLift_snd]

example : List Lean.Name := [
  ``HigherToposTheory.whiskerLeft_simplicialJoinInl_coneCylinderComparison,
  ``HigherToposTheory.whiskerLeft_simplicialJoinInr_coneCylinderComparison,
  ``HigherToposTheory.coneCylinderComparison_snd,
  ``HigherToposTheory.coneCylinderComparison_fst,
  ``HigherToposTheory.coneCylinderComparison_naturality_right,
  ``HigherToposTheory.coneCylinderComparison_naturality_left,
  ``HigherToposTheory.coneCylinderCollapse_coordinate,
  ``HigherToposTheory.coneCylinderCollapse_stdSimplex]
