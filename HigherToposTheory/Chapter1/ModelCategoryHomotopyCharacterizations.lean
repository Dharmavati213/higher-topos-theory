module

public import Mathlib.AlgebraicTopology.ModelCategory.Homotopy
import Mathlib.Tactic.TFAE

/-!
# Homotopy in a model category

The cylinder and path object characterizations of
[HTT Proposition A.2.2.1, pp. 811–812](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=829).
The source's cofibration and fibration conditions on the structure maps are
Mathlib's `Cylinder.IsGood` and `PathObject.IsGood`.
-/

public section

open CategoryTheory HomotopicalAlgebra

namespace HigherToposTheory

/-- HTT Proposition A.2.2.1. For maps from a cofibrant object to a fibrant object, left
homotopy on every or some good cylinder and right homotopy on every or some good path
object are equivalent, in that order. -/
theorem modelCategory_homotopy_tfae
    {C : Type*} [Category* C] [ModelCategory C]
    {X Y : C} [IsCofibrant X] [IsFibrant Y] (f g : X ⟶ Y) :
    List.TFAE
      [∀ P : Cylinder X, P.IsGood → Nonempty (P.LeftHomotopy f g),
       ∃ P : Cylinder X, P.IsGood ∧ Nonempty (P.LeftHomotopy f g),
       ∀ P : PathObject Y, P.IsGood → Nonempty (P.RightHomotopy f g),
       ∃ P : PathObject Y, P.IsGood ∧ Nonempty (P.RightHomotopy f g)] := by
  tfae_have 1 → 2
  | h => by
    obtain ⟨P, hP⟩ := Cylinder.exists_very_good X
    exact ⟨P, hP.toIsGood, h P hP.toIsGood⟩
  tfae_have 2 → 3
  | ⟨P, _, h⟩, Q, hQ => by
    let _ : Q.IsGood := hQ
    have hleft : LeftHomotopyRel f g := ⟨P, h⟩
    exact ⟨hleft.rightHomotopy Q⟩
  tfae_have 3 → 4
  | h => by
    obtain ⟨P, hP⟩ := PathObject.exists_very_good Y
    exact ⟨P, hP.toIsGood, h P hP.toIsGood⟩
  tfae_have 4 → 1
  | ⟨P, _, h⟩, Q, hQ => by
    let _ : Q.IsGood := hQ
    have hright : RightHomotopyRel f g := ⟨P, h⟩
    exact ⟨hright.leftHomotopy Q⟩
  tfae_finish

end HigherToposTheory
