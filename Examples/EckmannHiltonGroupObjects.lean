module

import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.GroupTheory.Perm.Fin

/-! Eckmann–Hilton in `Type`. The symmetric group on three letters carries no monoid object
structure in `Grp (Type)`, because its multiplication is not commutative. The integers form a
group object in `Grp (Type)` and in `CommGrp (Type)` whose outer multiplication is addition. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace HigherToposTheory.Examples

noncomputable section

/-- The symmetric group on three letters, as a group object in `Type`. -/
private abbrev symmetricThree : Grp (Type) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- No monoid object in `Grp (Type)` has the symmetric group on three letters as its underlying
group object. -/
example : IsEmpty (MonObj symmetricThree) := by
  refine ⟨fun _ ↦ ?_⟩
  have := eckmannHilton_grp_isCommMonObj symmetricThree
  have h := congr($(IsCommMonObj.mul_comm symmetricThree.X) (Equiv.swap 0 1, Equiv.swap 1 2))
  change (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) =
    Equiv.swap 0 1 * Equiv.swap 1 2 at h
  exact absurd h (by decide)

/-- The integers, as a commutative group object in `Type`. -/
private abbrev integers : CommGrp (Type) :=
  CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of (Multiplicative ℤ))

/-- The outer multiplication of the integers, as a group object in `Grp (Type)`, is addition. -/
example : μ[(commGrpToGrpGrp.obj integers).X].hom.hom
    ((Multiplicative.ofAdd 2, Multiplicative.ofAdd 3) : Multiplicative ℤ × Multiplicative ℤ) =
      Multiplicative.ofAdd (5 : ℤ) :=
  rfl

/-- The outer inverse of the integers, as a group object in `Grp (Type)`, is negation. -/
example : ι[(commGrpToGrpGrp.obj integers).X].hom.hom
    (Multiplicative.ofAdd 2 : Multiplicative ℤ) = Multiplicative.ofAdd (-2 : ℤ) :=
  rfl

/-- The outer multiplication of the integers, as a group object in `CommGrp (Type)`, is addition. -/
example : μ[(commGrpToGrpCommGrp.obj integers).X].hom.hom.hom
    ((Multiplicative.ofAdd 2, Multiplicative.ofAdd 3) : Multiplicative ℤ × Multiplicative ℤ) =
      Multiplicative.ofAdd (5 : ℤ) :=
  rfl

/-- Forgetting the outer structure recovers the integers. -/
example : (grpCommGrpEquivCommGrp.functor.obj (commGrpToGrpCommGrp.obj integers)).X =
    Multiplicative ℤ :=
  rfl

/-- The product of the integers with themselves in `CommGrp (Type)` is computed in `Type`. -/
example : (integers ⊗ integers).X = (Multiplicative ℤ × Multiplicative ℤ) :=
  rfl

end

end HigherToposTheory.Examples
