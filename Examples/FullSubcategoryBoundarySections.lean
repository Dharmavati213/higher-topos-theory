import HigherToposTheory.Chapter2.FullSubcategoryBoundarySections
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MorphismProperty Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory
open scoped Simplicial

namespace FullSubcategoryBoundarySectionsExamples

private abbrev I : SSet.{0} := Δ[1]
private abbrev E : SSet.{0} := I ⊗ coherentIso

private noncomputable abbrev projection : E ⟶ I := fst _ _

private def selected : ObjectProperty E.HomotopyCategory :=
  fun x ↦ ((snd I coherentIso).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x)) = coherentIso.x₀

-- The section of the projection stays at the first coherent endpoint,
-- and the other endpoint is genuinely excluded.
example :
    (∃ s : I ⟶ E, s ≫ projection = 𝟙 I ∧
      ∀ i : I _⦋0⦌, selected (SSet.HomotopyCategory.mk (s.app (op ⦋0⦌) i))) ∧
    ∀ i : I _⦋0⦌, ¬ selected (SSet.HomotopyCategory.mk (X := E) (i, coherentIso.x₁)) := by
  constructor
  · apply exists_section_fullSubcategory_of_trivialKanFibrations projection selected
    apply trivialKanFibrations_fullSubcategoryProjection
    · intro i
      let v : E _⦋0⦌ := (i, coherentIso.x₀)
      refine ⟨⟨v, (mem_fullSubcategory_obj_zero selected v).2 ?_⟩, rfl⟩
      rfl
    · intro n f g sq
      exact (coherentIso.rlp_cylinder_fst I (boundary (n + 1)).ι
        (monomorphisms.infer_property _)).sq_hasLift sq
  · intro i h
    apply Bool.false_ne_true
    have h' : coherentIso.x₁.{0} = coherentIso.x₀ := h
    exact congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) h'.symm

end FullSubcategoryBoundarySectionsExamples
