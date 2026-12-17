module
import HigherToposTheory.Chapter2.CoherentRelativeFirstFiberNaturality

open CategoryTheory HigherToposTheory
open scoped Simplicial

/-- Ordinary imports can still reduce the helper to precisely the original Book cone map. -/
example {X Y S T : SSet.{0}} (p : X ⟶ S) (q : Y ⟶ T)
    (i : X ⟶ Y) (b : S ⟶ T) (w : i ≫ q = p ≫ b) :
    relativeFirstFiberConeMap p q i b w = simplicialRelativeRightConeMap p q i b w := by
  rfl

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``relativeFirstFiberConeMap_eq]
