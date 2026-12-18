module

import HigherToposTheory.Chapter3.SharpMappingRightFibration
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction
  sectionSpaceHomEquiv_comp_restriction)
open scoped Simplicial

namespace SharpMappingRightFibrationExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev endpoint : point ⟶ interval := stdSimplex.δ (0 : Fin 2)
private abbrev walk := coherentIso.{0}
private noncomputable abbrev projection : interval ⊗ walk ⟶ interval := fst _ _

private theorem hRight : IsRightFibration projection := by
  intro n i hi
  exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)

private theorem hCart : IsCartesianFibration projection :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRight).1

private noncomputable abbrev projCart := (cartesianEdgeSubcomplex projection).ι ≫ projection

private noncomputable def sectionMap : interval ⟶ interval ⊗ walk :=
  lift (𝟙 interval) (SSet.const coherentIso.x₁)

private theorem sectionMap_over : sectionMap ≫ projection = 𝟙 interval :=
  CartesianMonoidalCategory.lift_fst _ _

private noncomputable def cartesianSection : interval ⟶ cartesianEdgeSubcomplex projection :=
  Subcomplex.lift sectionMap (range_le_cartesianEdgeSubcomplex sectionMap fun e ↦
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRight).2 (e ≫ sectionMap))

private theorem cartesianSection_over : cartesianSection ≫ projCart = 𝟙 interval := by
  have h : cartesianSection ≫ (cartesianEdgeSubcomplex projection).ι = sectionMap :=
    Subcomplex.lift_ι _ _
  change cartesianSection ≫ (cartesianEdgeSubcomplex projection).ι ≫ projection = _
  rw [← Category.assoc, h, sectionMap_over]

private noncomputable def chosenPoint : point ⟶ sectionSpace projCart (𝟙 interval) :=
  (sectionSpaceHomEquiv projCart (𝟙 interval) point).symm ⟨fst _ _ ≫ cartesianSection, by
    rw [Category.assoc, cartesianSection_over]⟩

private noncomputable abbrev markedTarget := MarkedSSetOver.mk (natural projection hCart) projection
private abbrev markedDiagram := MarkedSSetOver.mk (sharp.obj interval) (𝟙 interval)
private abbrev restrictedDiagram := MarkedSSetOver.mk (sharp.obj point) (endpoint ≫ 𝟙 interval)
private abbrev markedEndpoint : restrictedDiagram ⟶ markedDiagram :=
  Over.homMk (sharp.map endpoint) (MarkedSSet.hom_ext rfl)

-- The marked test recovers the section through the second walking-isomorphism vertex.
example :
    ((markedMapOverEquiv markedDiagram markedTarget _
      ((sharpHomEquivMarkedCore point _).symm
        (chosenPoint ≫ (sharpMapOverSharpIsoRightSections (𝟙 interval) hCart).inv))).val).hom =
      fst interval point ≫ sectionMap := by
  have h := sharpMapOverSharpIsoRightSections_family (𝟙 interval) hCart
    (chosenPoint ≫ (sharpMapOverSharpIsoRightSections (𝟙 interval) hCart).inv)
  let e := sharpMapOverSharpIsoRightSections (𝟙 interval) hCart
  have hComp : (chosenPoint ≫ e.inv) ≫ e.hom = chosenPoint := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hComp] at h
  rw [← h]
  have hPoint : (sectionSpaceHomEquiv projCart (𝟙 interval) point chosenPoint).val =
      fst interval point ≫ cartesianSection := by
    dsimp only [chosenPoint]
    rw [Equiv.apply_symm_apply]
  have hIncl : cartesianSection ≫ (cartesianEdgeSubcomplex projection).ι = sectionMap :=
    Subcomplex.lift_ι _ _
  change (sectionSpaceHomEquiv projCart (𝟙 interval) point chosenPoint).val ≫
    (cartesianEdgeSubcomplex projection).ι = _
  rw [hPoint, Category.assoc, hIncl]

-- Restricting the marked version of the chosen section to the terminal vertex
-- is the same as restricting the ordinary section there first.
example :
    chosenPoint ≫ (sharpMapOverSharpIsoRightSections (𝟙 interval) hCart).inv ≫
        (sharpMapOver markedDiagram markedTarget).ι ≫ flatMapOverPrecomp markedEndpoint markedTarget =
      chosenPoint ≫ sectionSpaceRestriction endpoint projCart (𝟙 interval) ≫
        (sharpMapOverSharpIsoRightSections (endpoint ≫ 𝟙 interval) hCart).inv ≫
        (sharpMapOver restrictedDiagram markedTarget).ι := by
  have h := sectionSpaceRestriction_comp_sharpMapOverSharpIsoRightSections_inv
    (𝟙 interval) hCart endpoint
  simpa only [Category.assoc] using congrArg (chosenPoint ≫ ·) h.symm

end SharpMappingRightFibrationExamples
