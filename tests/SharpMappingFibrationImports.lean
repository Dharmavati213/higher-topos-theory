module

import HigherToposTheory

open CategoryTheory HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped SSet.modelCategoryQuillen

universe u

example : List Lean.Name :=
  [``fibration_sharpMapOverPrecomp, ``fibration_sharpMapOverPrecomp_natural]

-- A client can use the public conclusion to fill any horn in the actual sharp restriction.
example {S Z : SSet.{u}} {X Y : MarkedSSetOver S} (i : X ⟶ Y) (hi : cofibrations i.left)
    {p : Z ⟶ S} (hp : IsCartesianFibration p) {n : ℕ} (k : Fin (n + 2)) :
    HasLiftingProperty (horn (n + 1) k).ι
      (sharpMapOverPrecomp i (MarkedSSetOver.mk (natural p hp) p)) := by
  have := fibration_sharpMapOverPrecomp_natural i hi hp
  infer_instance
