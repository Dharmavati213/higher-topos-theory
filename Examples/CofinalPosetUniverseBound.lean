module

import HigherToposTheory.Chapter5.CofinalPosetUniverseBound
import Mathlib.SetTheory.Cardinal.Regular

open CategoryTheory SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Cardinal

noncomputable section

namespace CofinalPosetUniverseBoundExample

attribute [local instance] uliftCategory

private abbrev D := ULift.{0} WalkingIdempotent.{0}

private def a : D := ⟨SingleObj.star _⟩

private def e : a ⟶ a := ⟨WalkingIdempotentEnd.idempotent⟩

private def F : Fin 2 ⥤ D := ComposableArrows.mk₁ e

private def atZero : StructuredArrow a F := StructuredArrow.mk (Y := 0) (𝟙 a)

private def atTop (g : a ⟶ a) : StructuredArrow a F := StructuredArrow.mk (Y := 1) g

private def label : π₀ (nerve (StructuredArrow a F)) → (a ⟶ a) :=
  walkingIdempotentCommaLabel F 1 (Fin.le_last ·)

-- The arrow out of 0 transports the identity to the idempotent.
example : label (π₀.mk (nerveEquiv.symm atZero)) = e := by
  unfold label
  rw [walkingIdempotentCommaLabel_apply]
  change 𝟙 a ≫ F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = e
  rw [Category.id_comp]
  rfl

-- The two arrows over the greatest element lie in different components.
example : π₀.mk (X := nerve (StructuredArrow a F)) (nerveEquiv.symm (atTop (𝟙 a))) ≠
    π₀.mk (X := nerve (StructuredArrow a F)) (nerveEquiv.symm (atTop e)) := by
  intro h
  have he := congrArg label h
  have he' := (walkingIdempotentCommaLabel_mk F 1 (Fin.le_last ·) (𝟙 a)).symm.trans
    (he.trans (walkingIdempotentCommaLabel_mk F 1 (Fin.le_last ·) e))
  exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down he')

private abbrev κ := Order.succ Cardinal.univ.{0, 0}

private theorem hκ : κ.IsRegular :=
  Cardinal.isRegular_succ Cardinal.aleph0_lt_univ.le

-- The regular cardinal is in universe 1, and the nerve and test posets are in universe 0.
example : IsKappaFiltered (Idem : SSet.{0}) κ :=
  isKappaFiltered_idem hκ

example (f : nerve (Fin 2) ⟶ Idem.{0}) : ¬ IsCofinal f := by
  apply not_isCofinal_idem_of_univ_le.{0, 0} (κ := κ) (Order.le_succ _) _ f
  exact (isKappaFiltered_nerve_iff hκ).2 fun S _ ↦ ⟨1, fun a _ ↦ Fin.le_last a⟩

end CofinalPosetUniverseBoundExample
