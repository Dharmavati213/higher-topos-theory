module

import HigherToposTheory.Chapter5.CompactGroups
import Mathlib.Data.ZMod.Basic

/-! The presentation with one generator whose square is the identity gives a compact group. -/

open CategoryTheory CategoryTheory.Limits Opposite

namespace HigherToposTheory.Examples

private def relators : Set (FreeGroup (Fin 1)) := {FreeGroup.of 0 ^ 2}

private abbrev CyclicTwo := PresentedGroup relators

private def generator : CyclicTwo := PresentedGroup.of 0

example : generator ^ 2 = 1 := by
  change (PresentedGroup.mk relators (FreeGroup.of 0)) ^ 2 = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

private def generatorImage (_ : Fin 1) : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

private def reduction : CyclicTwo →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := generatorImage) (by
    intro r hr
    have e : r = FreeGroup.of (0 : Fin 1) ^ 2 := hr
    rw [e, map_pow, FreeGroup.lift_apply_of]
    decide)

example : generator ≠ 1 := by
  intro h
  have e := congrArg reduction h
  rw [map_one] at e
  change reduction (PresentedGroup.of 0) = 1 at e
  have hgen : reduction (PresentedGroup.of 0) = Multiplicative.ofAdd (1 : ZMod 2) :=
    PresentedGroup.toGroup.of _
  rw [hgen] at e
  have e' := congrArg Multiplicative.toAdd e
  change (1 : ZMod 2) = 0 at e'
  exact one_ne_zero e'

example : PreservesFilteredColimits (coyoneda.obj (op (GrpCat.of CyclicTwo))) := by
  let _ : Finite relators := Set.finite_singleton _
  exact groupCoyoneda_preservesFilteredColimits (inferInstanceAs (Group.IsFinitelyPresented CyclicTwo))

end HigherToposTheory.Examples
