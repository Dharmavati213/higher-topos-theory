module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic

/-!
# The trivial model structure

[HTT Example A.2.1.2, p. 811](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=829)
endows a category with the model structure in which every morphism is a
cofibration and a fibration, and the weak equivalences are the isomorphisms.
The source assumes small limits and colimits. Mathlib's model category axioms
use only finite limits and colimits.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory

universe v u

variable (C : Type u) [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]

/-- The trivial model structure of HTT Example A.2.1.2. Select it locally
with `letI := trivialModelStructure C`. -/
@[expose, instance_reducible] def trivialModelStructure : ModelCategory C := by
  letI : CategoryWithCofibrations C := ⟨⊤⟩
  letI : CategoryWithFibrations C := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences C := ⟨MorphismProperty.isomorphisms C⟩
  exact {
    cm2 := by
      change (MorphismProperty.isomorphisms C).HasTwoOutOfThreeProperty
      infer_instance
    cm3a := by
      change (MorphismProperty.isomorphisms C).IsStableUnderRetracts
      infer_instance
    cm3b := ⟨by intros; trivial⟩
    cm3c := ⟨by intros; trivial⟩
    cm4a i _ _ hi _ := by
      have : IsIso i := hi.mem
      infer_instance
    cm4b _ p _ _ hp := by
      have : IsIso p := hp.mem
      infer_instance
    cm5a := ⟨fun {X _} f ↦ ⟨{
      Z := X
      i := 𝟙 X
      p := f
      hi := ⟨by trivial, by change IsIso (𝟙 X); infer_instance⟩
      hp := by trivial }⟩⟩
    cm5b := ⟨fun {_ Y} f ↦ ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      hi := by trivial
      hp := ⟨by trivial, by change IsIso (𝟙 Y); infer_instance⟩ }⟩⟩ }

/-- Every morphism is a cofibration in the trivial model structure. -/
theorem trivialModelStructure_cofibration {X Y : C} (f : X ⟶ Y) :
    letI := trivialModelStructure C
    Cofibration f := by
  let := trivialModelStructure C
  exact ⟨trivial⟩

/-- Every morphism is a fibration in the trivial model structure. -/
theorem trivialModelStructure_fibration {X Y : C} (f : X ⟶ Y) :
    letI := trivialModelStructure C
    Fibration f := by
  let := trivialModelStructure C
  exact ⟨trivial⟩

/-- The weak equivalences in the trivial model structure are exactly the isomorphisms. -/
theorem trivialModelStructure_weakEquivalence_iff {X Y : C} (f : X ⟶ Y) :
    letI := trivialModelStructure C
    WeakEquivalence f ↔ IsIso f := by
  let := trivialModelStructure C
  exact ⟨fun h ↦ h.mem, fun h ↦ ⟨h⟩⟩

end HigherToposTheory
