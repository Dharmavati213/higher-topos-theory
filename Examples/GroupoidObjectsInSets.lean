module

import HigherToposTheory.Chapter6.GroupoidObjectsInSets
import Mathlib.GroupTheory.Perm.Basic

/-!
# A groupoid object with nonidentity arrows

The probe `Bool` sees two copies of the one-object permutation groupoid.
A family with one swap and one identity stays distinct on the two points
after taking the comparison isomorphism and evaluating at the singleton.
-/

open CategoryTheory Opposite HigherToposTheory.GroupoidObjectsInSets

namespace GroupoidObjectsInSetsExamples

private abbrev G : Grpd.{0, 0} := Grpd.of (SingleObj (Equiv.Perm Bool))

private def objectFamily : Bool → G := fun _ ↦ SingleObj.star (Equiv.Perm Bool)

private def arrowFamily : objectFamily ⟶ objectFamily :=
  fun b ↦ if b then Equiv.swap false true else 𝟙 (objectFamily b)

example :
    let e := evaluationIso (families_isGroupoidObject G)
    let m := (e.hom.app (op Bool)).map arrowFamily
    (atPointFamiliesIso G).hom.map (m true) ≠ (atPointFamiliesIso G).hom.map (m false) := by
  dsimp only
  rw [evaluationIso_hom]
  change Equiv.swap false true ≠ (1 : Equiv.Perm Bool)
  intro h
  have hfalse := congrArg (fun f : Equiv.Perm Bool ↦ f false) h
  simp at hfalse

end GroupoidObjectsInSetsExamples
