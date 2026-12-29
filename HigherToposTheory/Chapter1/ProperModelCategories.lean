module

public import Mathlib.AlgebraicTopology.ModelCategory.Opposite

/-!
# Proper model categories

[HTT Definition A.2.4.1, p. 814](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=832).
The properness conditions specialize Mathlib's stability of morphism properties
under change of base or cobase to the classes of a model category.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory

universe v u

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- Weak equivalences in a left proper model category are preserved by cobase change
along cofibrations. -/
abbrev IsLeftProper : Prop :=
  (weakEquivalences C).IsStableUnderCobaseChangeAgainst (cofibrations C)

/-- Weak equivalences in a right proper model category are preserved by base change
along fibrations. -/
abbrev IsRightProper : Prop :=
  (weakEquivalences C).IsStableUnderBaseChangeAgainst (fibrations C)

/-- The left properness condition in the pushout square of HTT Definition A.2.4.1. -/
theorem isLeftProper_iff :
    IsLeftProper C ↔
      ∀ ⦃A B A' B' : C⦄ ⦃i : A ⟶ B⦄ ⦃j : A ⟶ A'⦄ ⦃j' : B ⟶ B'⦄ ⦃i' : A' ⟶ B'⦄,
        IsPushout i j j' i' → Cofibration i → WeakEquivalence j → WeakEquivalence j' := by
  constructor
  · intro h _ _ _ _ i j j' _ sq hi hj
    exact (weakEquivalence_iff j').2
      ((h.isStableUnderCobaseChangeAlong i ((cofibration_iff i).1 hi)).of_isPushout
        sq ((weakEquivalence_iff j).1 hj))
  · intro h
    constructor
    intro _ _ i hi
    constructor
    intro _ _ _ j' j sq hj
    exact (weakEquivalence_iff j').1
      (h sq ((cofibration_iff i).2 hi) ((weakEquivalence_iff j).2 hj))

/-- The right properness condition in the pullback square of HTT Definition A.2.4.1. -/
theorem isRightProper_iff :
    IsRightProper C ↔
      ∀ ⦃X' Y' X Y : C⦄ ⦃p' : X' ⟶ Y'⦄ ⦃q' : X' ⟶ X⦄ ⦃q : Y' ⟶ Y⦄ ⦃p : X ⟶ Y⦄,
        IsPullback p' q' q p → Fibration p → WeakEquivalence q → WeakEquivalence q' := by
  constructor
  · intro h _ _ _ _ _ q' q p sq hp hq
    exact (weakEquivalence_iff q').2
      ((h.isStableUnderBaseChangeAlong p ((fibration_iff p).1 hp)).of_isPullback
        sq ((weakEquivalence_iff q).1 hq))
  · intro h
    constructor
    intro _ _ p hp
    constructor
    intro _ _ _ q' q sq hq
    exact (weakEquivalence_iff q').1
      (h sq ((fibration_iff p).2 hp) ((weakEquivalence_iff q).2 hq))

/-- Left properness of the opposite model category is right properness. -/
theorem isLeftProper_op_iff : IsLeftProper Cᵒᵖ ↔ IsRightProper C := by
  rw [isLeftProper_iff, isRightProper_iff]
  constructor
  · intro h _ _ _ _ _ q' q p sq hp hq
    exact (weakEquivalences_op_iff q').1
      (h sq.op ((cofibration_op_iff p).2 hp) ((weakEquivalences_op_iff q).2 hq))
  · intro h _ _ _ _ i j j' _ sq hi hj
    exact (weakEquivalences_unop_iff j').1
      (h sq.unop ((fibration_unop_iff i).2 hi) ((weakEquivalences_unop_iff j).2 hj))

/-- Right properness of the opposite model category is left properness. -/
theorem isRightProper_op_iff : IsRightProper Cᵒᵖ ↔ IsLeftProper C := by
  rw [isRightProper_iff, isLeftProper_iff]
  constructor
  · intro h _ _ _ _ i j j' _ sq hi hj
    exact (weakEquivalences_op_iff j').1
      (h sq.op ((fibration_op_iff i).2 hi) ((weakEquivalences_op_iff j).2 hj))
  · intro h _ _ _ _ _ q' q p sq hp hq
    exact (weakEquivalences_unop_iff q').1
      (h sq.unop ((cofibration_unop_iff p).2 hp) ((weakEquivalences_unop_iff q).2 hq))

end HigherToposTheory
