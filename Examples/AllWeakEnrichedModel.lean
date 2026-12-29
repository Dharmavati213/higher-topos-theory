module

import HigherToposTheory.Chapter3.EnrichedModel.AllWeakModel
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace HigherToposTheoryExamples

noncomputable section

attribute [local instance] enrichedCategory

private def emptyToPoint : PEmpty ⟶ PUnit := ↾PEmpty.elim

private abbrev baseGenerators : MorphismProperty (Type) := ofHoms fun _ : Unit ↦ emptyToPoint

local instance : ModelCategory (Type) := by
  let S := baseGenerators
  let : HasFunctorialFactorization (weakSaturation.{0} S) S.rlp :=
    hasFunctorialFactorization_smallObject S
  let : IsWeakFactorizationSystem (weakSaturation.{0} S) S.rlp :=
    .mk' _ _ (fun f p hf hp ↦ weakSaturation_le_llp_rlp S f hf p hp)
  let : CategoryWithCofibrations (Type) := ⟨weakSaturation.{0} S⟩
  let : CategoryWithFibrations (Type) := ⟨S.rlp⟩
  let : CategoryWithWeakEquivalences (Type) := ⟨⊤⟩
  let : IsWeakFactorizationSystem (cofibrations (Type)) (trivialFibrations (Type)) := by
    change IsWeakFactorizationSystem (weakSaturation.{0} S) (S.rlp ⊓ ⊤)
    rw [inf_top_eq]
    infer_instance
  let : IsWeakFactorizationSystem (trivialCofibrations (Type)) (fibrations (Type)) := by
    change IsWeakFactorizationSystem (weakSaturation.{0} S ⊓ ⊤) S.rlp
    rw [inf_top_eq]
    infer_instance
  let : (weakEquivalences (Type)).HasTwoOutOfThreeProperty :=
    inferInstanceAs (⊤ : MorphismProperty (Type)).HasTwoOutOfThreeProperty
  exact ModelCategory.mk' (Type)

local instance (Z : Type) : PreservesColimitsOfSize.{0,0} (tensorRight Z) where
  preservesColimitsOfShape := preservesColimitsOfShape_of_natIso
    (show tensorLeft Z ≅ tensorRight Z from
      NatIso.ofComponents (fun T ↦ β_ Z T) (by intros; ext; rfl))

private theorem allWeak : weakEquivalences (Type) = ⊤ := rfl

local instance : (weakEquivalences (Type)).IsMonoidal := allWeak_isMonoidal allWeak

-- The empty-to-point enriched map is a cofibration and fails the weak test.
-- Adding a second point is weak but fails the object lifting test for fibrations.
-- The walking map of the empty-to-point generator fails the Hom lifting test.
example : ∃ M : ModelCategory (EnrichedCat.{0,1,0} (Type)), letI := M
    Cofibration (addObject.{0,0,1} (Type)) ∧ ¬ WeakEquivalence (addObject.{0,0,1} (Type)) ∧
    Cofibration (addSecondPoint (V := Type)) ∧ WeakEquivalence (addSecondPoint (V := Type)) ∧
    ¬ Fibration (addSecondPoint (V := Type)) ∧
    ¬ Fibration (walkingArrowMap.{0,0,1} emptyToPoint) := by
  obtain ⟨_, _, _, _, _, M, _, hC, hW, hJ, hF, _⟩ :=
    exists_allWeak_enrichedModelCategory (fun _ : Unit ↦ emptyToPoint) allWeak
  let := M
  have hAdd : Cofibration (addObject.{0,0,1} (Type)) := by
    rw [cofibration_iff, hC]
    exact le_weakSaturation _ _ (ofHoms.mk none)
  have hJ₂ : trivialCofibrations _ (addSecondPoint (V := Type)) := by
    rw [hJ]
    exact le_weakSaturation _ _ (ofHoms.mk none)
  obtain ⟨hC₂, hW₂⟩ := (mem_trivialCofibrations_iff _).1 hJ₂
  refine ⟨M, hAdd, ?_, hC₂, hW₂, ?_, ?_⟩
  · rw [weakEquivalence_iff, hW, enrichedWeakEquivalences_iff_nonempty allWeak]
    intro h
    obtain ⟨x⟩ := h.2 ⟨PUnit.unit⟩
    exact x.elim
  · rw [fibration_iff, hF, allWeakTrivialGenerators_rlp_iff]
    intro h
    obtain ⟨x, hx⟩ := h.1 ⟨PUnit.unit⟩ ⟨⟨true⟩, PUnit.unit⟩
    have e : false = true := congrArg (fun y ↦ y.1.down) hx
    exact Bool.noConfusion e

  · rw [fibration_iff, hF, allWeakTrivialGenerators_rlp_iff]
    intro h
    have hLift := lifts_on_hom_of_lifts_walkingArrow _ emptyToPoint (h.2 ())
      WalkingArrow.Obj.source WalkingArrow.Obj.target
    change HasLiftingProperty emptyToPoint emptyToPoint at hLift
    let sq : CommSq (𝟙 PEmpty) emptyToPoint emptyToPoint (𝟙 PUnit) := ⟨by simp⟩
    have := hLift.sq_hasLift sq
    exact (sq.lift PUnit.unit).elim

end

end HigherToposTheoryExamples
