module

import HigherToposTheory.Chapter5.ConeCylinderComparison

/-!
Narrow-import witnesses for the comparison `K ⊗ (B ⋆ Δ⁰) ⟶ (K ⊗ B) ⋆ Δ⁰`, infrastructure for
HTT Proposition 5.3.1.22. Run with
`lake env lean -DwarningAsError=true tests/ConeCylinderComparisonImports.lean` after building
the Book.

The module alone supplies the comparison, the cylinder collapse, the fiber-product lift into
`(X₁ ⊗ X₂) ⋆ Y` and their equations. This file is itself a module, so it sees only what the
module exports. The axiom audit lists every public theorem and definition.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherToposTheory SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace ConeCylinderComparisonImportTests

noncomputable example (K B : SSet.{u}) :
    K ⊗ simplicialJoin B (Δ[0] : SSet.{u}) ⟶ simplicialJoin (K ⊗ B) (Δ[0] : SSet.{u}) :=
  coneCylinderComparison K B

example (K B : SSet.{u}) :
    (K ◁ simplicialJoinInl B Δ[0]) ≫ coneCylinderComparison K B =
      simplicialJoinInl (K ⊗ B) Δ[0] :=
  whiskerLeft_simplicialJoinInl_coneCylinderComparison K B

example (K B : SSet.{u}) :
    (K ◁ simplicialJoinInr B Δ[0]) ≫ coneCylinderComparison K B =
      snd K Δ[0] ≫ simplicialJoinInr (K ⊗ B) Δ[0] :=
  whiskerLeft_simplicialJoinInr_coneCylinderComparison K B

example (K B : SSet.{u}) :
    coneCylinderComparison K B ≫ simplicialJoinBifunctor.map (snd K B ×ₘ 𝟙 Δ[0]) =
      snd K (simplicialJoin B Δ[0]) :=
  coneCylinderComparison_snd K B

example (K B : SSet.{u}) :
    coneCylinderComparison K B ≫ simplicialJoinBifunctor.map (fst K B ×ₘ 𝟙 Δ[0]) =
      lift (snd _ _ ≫ simplicialRightConeCoordinate B) (fst _ _) ≫ coneCylinderCollapse K :=
  coneCylinderComparison_fst K B

example (K : SSet.{u}) {B B' : SSet.{u}} (g : B ⟶ B') :
    (K ◁ simplicialJoinBifunctor.map (g ×ₘ 𝟙 Δ[0])) ≫ coneCylinderComparison K B' =
      coneCylinderComparison K B ≫ simplicialJoinBifunctor.map ((K ◁ g) ×ₘ 𝟙 Δ[0]) :=
  coneCylinderComparison_naturality_right K g

example {K K' : SSet.{u}} (f : K ⟶ K') (B : SSet.{u}) :
    (f ▷ simplicialJoin B Δ[0]) ≫ coneCylinderComparison K' B =
      coneCylinderComparison K B ≫ simplicialJoinBifunctor.map ((f ▷ B) ×ₘ 𝟙 Δ[0]) :=
  coneCylinderComparison_naturality_left f B

example (K : SSet.{u}) :
    coneCylinderCollapse K ≫ simplicialRightConeCoordinate K = fst _ _ :=
  coneCylinderCollapse_coordinate K

example (n : ℕ) :
    coneCylinderCollapse (Δ[n] : SSet.{u}) =
      LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n :=
  coneCylinderCollapse_stdSimplex n

example {T X₁ X₂ Y : SSet.{u}} {f g : T ⟶ simplicialJoin (X₁ ⊗ X₂) Y}
    (h₁ : f ≫ simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y) =
      g ≫ simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y))
    (h₂ : f ≫ simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y) =
      g ≫ simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y)) : f = g :=
  simplicialJoin_prod_hom_ext h₁ h₂

end ConeCylinderComparisonImportTests

/-! ### Axiom audit -/

#print axioms simplicialRightConeCoordinate
#print axioms simplicialJoinInl_simplicialRightConeCoordinate
#print axioms simplicialJoinInr_simplicialRightConeCoordinate
#print axioms simplicialRightConeCoordinate_naturality
#print axioms simplicialRightConeCoordinate_point
#print axioms coneCylinderCollapse
#print axioms coneCylinderCollapse_stdSimplex
#print axioms coneCylinderCollapse_naturality
#print axioms leftCylinderEndpoint_zero_coneCylinderCollapse
#print axioms leftCylinderEndpoint_one_coneCylinderCollapse
#print axioms coneCylinderCollapse_coordinate
#print axioms simplicialJoinProdLift
#print axioms simplicialJoinProdLift_fst
#print axioms simplicialJoinProdLift_snd
#print axioms simplicialJoin_prod_hom_ext
#print axioms coneCylinderComparison
#print axioms coneCylinderComparison_fst
#print axioms coneCylinderComparison_snd
#print axioms whiskerLeft_simplicialJoinInl_coneCylinderComparison
#print axioms whiskerLeft_simplicialJoinInr_coneCylinderComparison
#print axioms coneCylinderComparison_naturality_right
#print axioms coneCylinderComparison_naturality_left
