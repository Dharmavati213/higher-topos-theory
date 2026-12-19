module

import HigherToposTheory.Chapter5.EnrichedFilteredness
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory MonoidalCategory HigherToposTheory
open LeanFormalizations.Quasicategories

namespace EnrichedFilterednessExamples

private abbrev EndBool := Function.End Bool
private abbrev OneObject := SingleObj EndBool

private inductive TwoObjects
  | left
  | right

local instance : Category TwoObjects where
  Hom _ _ := EndBool
  id _ := 1
  comp f g := g * f
  id_comp f := mul_one f
  comp_id f := one_mul f
  assoc f g h := (mul_assoc h g f).symm

local instance : EnrichedCategory (Type 0) OneObject :=
  enrichedCategoryTypeOfCategory OneObject

local instance : EnrichedCategory (Type 0) TwoObjects :=
  enrichedCategoryTypeOfCategory TwoObjects

private def includeLeft : EnrichedFunctor (Type 0) OneObject TwoObjects where
  obj _ := .left
  map _ _ := 𝟙 EndBool
  map_id _ := rfl
  map_comp _ _ _ := rfl

private theorem includeLeft_equivalence : EnrichedEquivalence.IsEquivalence includeLeft := by
  apply EnrichedEquivalence.of_fullyFaithful_essSurj
  · intro x y
    exact IsIso.id _
  · constructor
    intro y
    refine ⟨SingleObj.star EndBool, ⟨⟨↾fun _ ↦ (1 : EndBool), ↾fun _ ↦ (1 : EndBool),
      rfl, rfl⟩⟩⟩

private abbrev terminalUnit := CartesianMonoidalCategory.isTerminalTensorUnit (C := Type 0)
private abbrev zero : EndBool := fun _ ↦ false

private theorem oneObject_filtered : IsEnrichedFilteredFor (fun _ ↦ Bool) terminalUnit OneObject := by
  constructor
  · intro n objects
    exact ⟨SingleObj.star EndBool, fun i ↦ ⟨↾fun _ ↦ (1 : EndBool)⟩⟩
  · intro x y n f
    exact ⟨SingleObj.star EndBool, ↾fun _ ↦ zero, ↾fun _ ↦ zero, rfl⟩

private abbrev right := ForgetEnrichment.of (Type 0) TwoObjects.right

-- The two points give different maps, namely the identity and Boolean negation.
private def test : Bool ⟶ (right ⟶[Type 0] right) :=
  ↾fun b ↦ if b then Bool.not else id

example : test false false ≠ test true false := by decide

-- The object outside the literal image can be used in both endpoints of the tested hom.
example :
    ∃ (z : ForgetEnrichment (Type 0) TwoObjects) (q : right ⟶ z) (a : right ⟶ z),
      test ≫ eHomWhiskerLeft (Type 0) right q = terminalUnit.from Bool ≫ eHomEquiv (Type 0) a :=
  ((isEnrichedFilteredFor_iff_of_equivalence includeLeft includeLeft_equivalence).1
    oneObject_filtered).2 right right 0 test

end EnrichedFilterednessExamples
