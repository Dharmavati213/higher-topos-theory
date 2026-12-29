module

import HigherToposTheory.Chapter1.CoherentComponentNerveAdjunction

/-! The original adjunction sends a functor out of the components of the walking
arrow to a simplicial map that distinguishes its two endpoints. -/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

private abbrev walkingArrow : Cat.{0, 0} := Cat.of (ULift.{0} (Fin 2))

private noncomputable def walkingArrowTranspose :
    (coherentRealization ⋙ simplicialComponentFunctor).obj Δ[1] ⟶ walkingArrow :=
  (coherentComponentNerveAdjunction.homEquiv Δ[1] walkingArrow).symm (stdSimplex.isoNerve 1).hom

/-- Evaluating the transposed functor through the actual unit recovers both endpoints. -/
private theorem unit_transpose_vertex (i : Fin 2) :
    ((coherentComponentNerveAdjunction.unit.app Δ[1] ≫ nerveFunctor.map walkingArrowTranspose).app
      (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm i) = nerveEquiv.symm (ULift.up i) := by
  have h : coherentComponentNerveAdjunction.homEquiv Δ[1] walkingArrow walkingArrowTranspose =
      (stdSimplex.isoNerve 1).hom :=
    Equiv.apply_symm_apply _ _
  have e := (coherentComponentNerveAdjunction.homEquiv_apply
    Δ[1] walkingArrow walkingArrowTranspose).symm.trans h
  exact (ConcreteCategory.congr_hom (congr_app e _) _).trans (ComposableArrows.ext₀ rfl)

example :
    let f := coherentComponentNerveAdjunction.unit.app Δ[1] ≫ nerveFunctor.map walkingArrowTranspose
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  dsimp only
  rw [unit_transpose_vertex, unit_transpose_vertex]
  intro h
  have h' := congrArg (fun x : ULift.{0} (Fin 2) ↦ x.down) (nerveEquiv.symm.injective h)
  exact (by decide : (0 : Fin 2) ≠ 1) h'
