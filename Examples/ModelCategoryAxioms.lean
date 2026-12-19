module

import HigherToposTheory.Chapter1.ModelCategoryAxioms
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Order.BooleanAlgebra.Set

/-! The source axioms give a model structure on the subset order of a singleton.
Every arrow is a weak equivalence and a fibration. Only isomorphisms are cofibrations. -/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheoryExamples

private abbrev Chain := Set Unit

local instance : CategoryWithCofibrations Chain := ⟨MorphismProperty.isomorphisms Chain⟩
local instance : CategoryWithFibrations Chain := ⟨⊤⟩
local instance : CategoryWithWeakEquivalences Chain := ⟨⊤⟩

private theorem sourceAxioms : ModelCategoryAxioms.{0, 0, 1, 0} Chain := by
  have factor : (cofibrations Chain).HasFactorization (fibrations Chain) :=
    ⟨fun {X _} f ↦ ⟨{
      Z := X
      i := 𝟙 X
      p := f
      hi := by change IsIso (𝟙 X); infer_instance
      hp := trivial }⟩⟩
  have retractsAll : (⊤ : MorphismProperty Chain).IsStableUnderRetracts :=
    ⟨by intros; trivial⟩
  have liftIso {A B X Y : Chain} (i : A ⟶ B) (p : X ⟶ Y)
      (hi : cofibrations Chain i) : HasLiftingProperty i p := by
    have : IsIso i := hi
    infer_instance
  exact {
    hasLimits := inferInstance
    hasColimits := inferInstance
    twoOutOfThree := inferInstanceAs (⊤ : MorphismProperty Chain).HasTwoOutOfThreeProperty
    cofibrationsRetracts :=
      inferInstanceAs (MorphismProperty.isomorphisms Chain).IsStableUnderRetracts
    fibrationsRetracts := retractsAll
    weakEquivalencesRetracts := retractsAll
    liftCofibration := fun i p hi _ ↦ liftIso i p hi
    liftTrivialCofibration := fun i p hi _ ↦ liftIso i p hi.1
    factorCofibration := by
      change (cofibrations Chain).HasFactorization (fibrations Chain ⊓ ⊤)
      simpa only [inf_top_eq] using factor
    factorTrivialCofibration := by
      change (cofibrations Chain ⊓ ⊤).HasFactorization (fibrations Chain)
      simpa only [inf_top_eq] using factor }

private def inclusion : (∅ : Chain) ⟶ Set.univ :=
  homOfLE (Set.empty_subset _)

example : (∃ (Z : Chain) (i : (∅ : Chain) ⟶ Z) (p : Z ⟶ Set.univ),
    i ≫ p = inclusion ∧ IsIso i ∧ HasLiftingProperty i inclusion) ∧
    trivialFibrations Chain inclusion ∧ ¬ trivialCofibrations Chain inclusion := by
  let := sourceAxioms.toModelCategory
  have : HasLimitsOfSize.{1, 0} Chain := sourceAxioms.hasLimits
  have : HasColimitsOfSize.{1, 0} Chain := sourceAxioms.hasColimits
  have printed := modelCategoryAxioms_of_modelCategory.{0, 0, 1, 0} Chain
  have := printed.factorCofibration
  let factor := MorphismProperty.factorizationData (cofibrations Chain)
    (trivialFibrations Chain) inclusion
  have ht : trivialFibrations Chain inclusion := ⟨trivial, trivial⟩
  refine ⟨⟨factor.Z, factor.i, factor.p, factor.fac, factor.hi,
    printed.liftCofibration factor.i inclusion factor.hi ht⟩, ht, fun h ↦ ?_⟩
  have eq : (∅ : Chain) = Set.univ := (PartialOrder.isIso_iff_eq inclusion).mp h.1
  have mem : () ∈ (∅ : Chain) := by rw [eq]; simp
  simp at mem

example : IsFibrant (∅ : Chain) ∧ IsCofibrant (⊥_ Chain) := by
  let := sourceAxioms.toModelCategory
  refine ⟨(isFibrant_iff _).2 ⟨trivial⟩, (isCofibrant_iff _).2 ?_⟩
  have he : initial.to (⊥_ Chain) = 𝟙 (⊥_ Chain) := Subsingleton.elim _ _
  rw [he]
  infer_instance

end HigherToposTheoryExamples
