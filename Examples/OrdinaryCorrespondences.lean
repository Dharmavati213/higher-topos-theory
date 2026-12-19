module

import HigherToposTheory.Chapter2.OrdinaryCorrespondences

/-!
The hom correspondence between two copies of `Type` has mixed arrows that
are genuine functions. Boolean negation and the constant false function
check the two composition actions, as well as the comparison after
reconstructing the category from its projection to the interval.
-/

open CategoryTheory Opposite
open HigherToposTheory.OrdinaryCorrespondence

namespace HigherToposTheory.Examples.OrdinaryCorrespondences

private def homCorrespondence : Correspondence (Type 0) (Type 0) where
  obj xy := xy.1.unop ⟶ xy.2
  map f := TypeCat.ofHom fun m => f.1.unop ≫ m ≫ f.2
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [Category.assoc]

private def toggle : Bool ⟶ Bool := TypeCat.ofHom not
private def reset : Bool ⟶ Bool := TypeCat.ofHom fun _ => false

private def leftBool : Collage homCorrespondence := Sum.inl Bool
private def rightBool : Collage homCorrespondence := Sum.inr Bool

private def mixedReset : leftBool ⟶ rightBool := reset
private def leftToggle : leftBool ⟶ leftBool := toggle
private def rightToggle : rightBool ⟶ rightBool := toggle

example : (projection homCorrespondence).obj leftBool = 0 ∧
    (projection homCorrespondence).obj rightBool = 1 ∧
    (projection homCorrespondence).map mixedReset = homOfLE (by decide) :=
  ⟨rfl, rfl, rfl⟩

-- The same nonidentity arrow acts on opposite sides of a mixed arrow.
example : (show Bool ⟶ Bool from leftToggle ≫ mixedReset) false = false ∧
    (show Bool ⟶ Bool from mixedReset ≫ rightToggle) false = true :=
  ⟨rfl, rfl⟩

example : leftToggle ≫ mixedReset ≠ mixedReset ≫ rightToggle := by
  intro h
  exact Bool.false_ne_true (congrArg (fun m : Bool ⟶ Bool => m false) h)

-- The reconstructed mixed arrow is sent to the actual original arrow.
example : (reconstructEquivalence (projection homCorrespondence)).functor.map
      (X := Sum.inl ((leftFiber homCorrespondence).obj Bool))
      (Y := Sum.inr ((rightFiber homCorrespondence).obj Bool))
      (show (mixedHom (projection homCorrespondence)).obj
          (op ((leftFiber homCorrespondence).obj Bool),
            (rightFiber homCorrespondence).obj Bool) from mixedReset) = mixedReset := rfl

end HigherToposTheory.Examples.OrdinaryCorrespondences
