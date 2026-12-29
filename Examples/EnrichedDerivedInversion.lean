module

import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion
import HigherToposTheory.Chapter1.ProjectiveDiagramModel

/-!
# Inversion through a moving enriched edge

The two objects of the walking enriched isomorphism exchange places. The
comparison on the chosen replacement pushouts keeps the two characteristic
legs of the pushout diagram.
-/

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace EnrichedDerivedInversionExamples

attribute [local instance] enrichedCategory

open scoped SSet.modelCategoryQuillen

noncomputable section

private abbrev V := SSet.{0}
local instance : ModelCategory V := kanQuillenModelCategory

private abbrev A := EnrichedCat.{0,1,0} V
private abbrev interval : A := walkingArrow (𝟙_ V)
private abbrev twoObjects : A := walkingIsomorphism V
private abbrev forward : interval ⟶ twoObjects := walkingArrowToIsomorphism V

private def swap : twoObjects ⟶ twoObjects where
  obj
    | .source => .target
    | .target => .source
  map _ _ := 𝟙 _
  map_id _ := Category.id_comp _
  map_comp _ _ _ := isTerminalTensorUnit.hom_ext _ _

private instance : IsIso swap := by
  have h : swap ≫ swap = 𝟙 _ := by
    apply EnrichedFunctor.ext V (fun x ↦ by cases x <;> rfl)
    intro x y
    exact isTerminalTensorUnit.hom_ext _ _
  exact ⟨⟨swap, h, h⟩⟩

private def replacement (M : ModelCategory A) :=
  letI := M
  factorizationData (cofibrations A) (trivialFibrations A) forward

/-- Check the literal comparison for a cofibrant classifier and preservation
of a weak equivalence reversing the original two distinct endpoints. -/
example (M : ModelCategory A) (hProper : letI := M; IsLeftProper A) :
    letI := M
    let d := replacement M
    WeakEquivalence (strictInversionComparison d.i d.p d.fac d.i) ∧
    WeakEquivalence (derivedInversionMap d.i forward swap) ∧
    pushout.inl d.i forward ≫ derivedInversionMap d.i forward swap =
      pushout.inl d.i (forward ≫ swap) ∧
    pushout.inr d.i forward ≫ derivedInversionMap d.i forward swap =
      swap ≫ pushout.inr d.i (forward ≫ swap) ∧
    (forward ≫ swap).obj WalkingArrow.Obj.source = forward.obj WalkingArrow.Obj.target ∧
    (forward ≫ swap).obj WalkingArrow.Obj.target = forward.obj WalkingArrow.Obj.source ∧
    (forward ≫ swap).obj WalkingArrow.Obj.source ≠ forward.obj WalkingArrow.Obj.source := by
  let := M
  let d := replacement M
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  refine ⟨weakEquivalence_strictInversionComparison hProper d.i d.p d.fac d.i,
    weakEquivalence_derivedInversionMap hProper d.i forward swap,
    inl_derivedInversionMap _ _ _, inr_derivedInversionMap _ _ _, rfl, rfl, ?_⟩
  intro h
  change WalkingIsomorphismObject.target = WalkingIsomorphismObject.source at h
  cases h

end

end EnrichedDerivedInversionExamples
