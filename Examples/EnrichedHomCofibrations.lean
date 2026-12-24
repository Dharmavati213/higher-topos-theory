module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomCofibrations
import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-! The fold identifies two original labels on the forward Hom of a walking arrow. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

local instance (K : Type) : PreservesColimitsOfSize.{0,0} (tensorRight K) where
  preservesColimitsOfShape := preservesColimitsOfShape_of_natIso
    (show tensorLeft K ≅ tensorRight K from
      NatIso.ofComponents (fun L ↦ β_ K L) (by intros; ext; rfl))

private def generatorDomain : Bool → Type
  | false => PEmpty
  | true => Bool

private def generator (b : Bool) : generatorDomain b ⟶ PUnit := ↾fun _ ↦ PUnit.unit

private abbrev fold := walkingArrowMap (generator true)

private abbrev forwardHom := fold.map WalkingArrow.Obj.source WalkingArrow.Obj.target

example [ModelCategory (EnrichedCat.{0,1,0} (Type 0))]
    (hgen : weakSaturation.{0} (ofHoms generator) = cofibrations (Type 0))
    (hmodel : cofibrations (EnrichedCat.{0,1,0} (Type 0)) =
      weakSaturation.{0} (sourceCofibrationGenerators generator)) :
    Cofibration forwardHom ∧ ¬ IsIso forwardHom := by
  let : Cofibration fold := (cofibration_iff _).2
    (hmodel.symm ▸ le_weakSaturation _ fold ⟨some true⟩)
  refine ⟨cofibration_hom_of_enrichedCofibration
    (fun _ ↦ trivialModelStructure_cofibration (Type 0) _)
    (fun _ _ _ _ ↦ trivialModelStructure_cofibration (Type 0) _)
    generator hgen hmodel fold WalkingArrow.Obj.source WalkingArrow.Obj.target, ?_⟩
  intro h
  have collapse : forwardHom false = forwardHom true := rfl
  exact (by decide : false ≠ true) (((CategoryTheory.isIso_iff_bijective _).1 h).1 collapse)

end

end HigherToposTheory.EnrichedModel
