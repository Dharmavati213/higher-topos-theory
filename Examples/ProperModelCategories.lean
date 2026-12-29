module

import HigherToposTheory.Chapter1.ProperModelCategories
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Order.Fin.Basic

/-!
The three-element chain has a model structure with all maps cofibrations and
weak equivalences, and only isomorphisms as fibrations. The map `0 ⟶ 2`
pushed out along `0 ⟶ 1` gives `1 ⟶ 2`. Its opposite is a pullback
along a fibration. Both weak equivalences on each square are nonisomorphisms.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory.Examples

private abbrev Chain := Fin 3

local instance cofibrationsChain : CategoryWithCofibrations Chain := ⟨⊤⟩
local instance fibrationsChain : CategoryWithFibrations Chain := ⟨MorphismProperty.isomorphisms Chain⟩
local instance weakEquivalencesChain : CategoryWithWeakEquivalences Chain := ⟨⊤⟩

private theorem factorization :
    (⊤ : MorphismProperty Chain).HasFactorization (MorphismProperty.isomorphisms Chain) :=
  ⟨fun {_ Y} f ↦ ⟨⟨Y, f, 𝟙 Y, by simp, trivial, inferInstanceAs (IsIso (𝟙 Y))⟩⟩⟩

local instance : ModelCategory Chain where
  categoryWithCofibrations := cofibrationsChain
  categoryWithFibrations := fibrationsChain
  categoryWithWeakEquivalences := weakEquivalencesChain
  cm2 := inferInstanceAs (⊤ : MorphismProperty Chain).HasTwoOutOfThreeProperty
  cm3a := ⟨fun _ _ ↦ trivial⟩
  cm3b := inferInstanceAs (MorphismProperty.isomorphisms Chain).IsStableUnderRetracts
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a _ p _ _ hp := by
    have : IsIso p := hp.mem
    infer_instance
  cm4b _ p _ hp _ := by
    have : IsIso p := hp.mem
    infer_instance
  cm5a := by
    change ((⊤ : MorphismProperty Chain) ⊓ ⊤).HasFactorization
      (MorphismProperty.isomorphisms Chain)
    simpa only [inf_top_eq] using factorization
  cm5b := by
    change (⊤ : MorphismProperty Chain).HasFactorization
      (MorphismProperty.isomorphisms Chain ⊓ ⊤)
    simpa only [inf_top_eq] using factorization

private def i : (0 : Chain) ⟶ 1 := homOfLE (by decide)
private def j : (0 : Chain) ⟶ 2 := homOfLE (by decide)
private def j' : (1 : Chain) ⟶ 2 := homOfLE (by decide)

private theorem pushout : IsPushout i j j' (𝟙 (2 : Chain)) :=
  IsPushout.of_isColimit <| PushoutCocone.IsColimit.mk (Subsingleton.elim _ _)
    (fun s ↦ s.inr) (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)

private theorem leftProperChain : IsLeftProper Chain :=
  (isLeftProper_iff Chain).2 (by
    intro _ _ _ _ _ _ e _ _ _ _
    exact (weakEquivalence_iff e).2 trivial)

example : WeakEquivalence j' ∧ WeakEquivalence j'.op ∧ ¬ IsIso j ∧ ¬ IsIso j' := by
  have hi : Cofibration i := (cofibration_iff i).2 trivial
  have hj : WeakEquivalence j := (weakEquivalence_iff j).2 trivial
  have hRight := (isRightProper_op_iff Chain).2 leftProperChain
  refine ⟨(isLeftProper_iff Chain).1 leftProperChain pushout hi hj, ?_, ?_, ?_⟩
  · exact (isRightProper_iff Chainᵒᵖ).1 hRight pushout.op
      ((fibration_op_iff i).2 hi) ((weakEquivalences_op_iff j).2 hj)
  · exact fun h ↦ (by decide : (0 : Chain) ≠ 2) ((PartialOrder.isIso_iff_eq j).1 h)
  · exact fun h ↦ (by decide : (1 : Chain) ≠ 2) ((PartialOrder.isIso_iff_eq j').1 h)

end HigherToposTheory.Examples
