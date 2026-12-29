module

import HigherToposTheory.Chapter3.TransfiniteCoproducts
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# A two-cell refinement in types

Attach two points to a Boolean root. At the first successor the new point lies
outside the image of the previous stage. The terminal comparison carries the
root to its original summand of the prescribed pushout.
-/

open CategoryTheory Limits HigherToposTheory.TransfiniteCoproduct

namespace HigherToposTheory.Examples.SingleCellRefinement

noncomputable local instance : SuccOrder (WithTop (Fin 2)) := SuccOrder.ofLinearWellFoundedLT _

private abbrev domains : Discrete (Fin 2) ⥤ Type := Discrete.functor fun _ ↦ PEmpty

private abbrev codomains : Discrete (Fin 2) ⥤ Type := Discrete.functor fun _ ↦ PUnit

private def cells : domains ⟶ codomains :=
  Discrete.natTrans fun _ ↦ ↾PEmpty.elim

private noncomputable def initialDomains : IsInitial (colimit domains) := by
  refine ((Types.initial_iff_empty _).2 ⟨fun x ↦ ?_⟩).some
  obtain ⟨_, y, _⟩ := Types.jointly_surjective' x
  exact PEmpty.elim y

private noncomputable def refined :
    SingleCellRefinement cells (↾Sum.inl : Bool ⟶ Bool ⊕ colimit codomains) := by
  let a : colimit domains ⟶ Bool := initialDomains.to Bool
  have sq := IsPushout.of_isColimit_binaryCofan_of_isInitial
    (Types.binaryCoproductColimit Bool (colimit codomains)) initialDomains
  exact singleCellRefinementOfPushout (a := a) cells
    ((initialDomains.hom_ext (initialDomains.to (colimit codomains)) (colim.map cells)) ▸ sq)

example :
    (refined.diagram.obj ⊤).hom true ≠ (refined.diagram.obj ⊤).hom false := by
  intro h
  have hf := ConcreteCategory.congr_hom (Under.w refined.terminal.hom)
  exact Bool.false_ne_true (Sum.inl_injective ((hf true).symm.trans
    ((congrArg refined.terminal.hom.right h).trans (hf false)))).symm

-- The first cell has an empty domain. The pushout property of the actual
-- stage map separates the new point from every point already present.
example : ∃ y : (refined.diagram.obj (Order.succ ((0 : Fin 2) : WithTop (Fin 2)))).right,
    ∀ x : (refined.diagram.obj ((0 : Fin 2) : WithTop (Fin 2))).right,
      (refined.diagram.map (homOfLE (Order.le_succ ((0 : Fin 2) : WithTop (Fin 2))))).right x ≠ y := by
  obtain ⟨a, b, h⟩ := refined.isPushout 0
  refine ⟨b PUnit.unit, fun x hx ↦ ?_⟩
  let new : PUnit ⟶ Bool := ↾fun _ ↦ true
  let old : (refined.diagram.obj ((0 : Fin 2) : WithTop (Fin 2))).right ⟶ Bool := ↾fun _ ↦ false
  have he : cells.app ⟨0⟩ ≫ new = a ≫ old := by
    ext x
    exact PEmpty.elim x
  let d := h.desc new old he
  have hnew := ConcreteCategory.congr_hom (h.inl_desc new old he) PUnit.unit
  have hold := ConcreteCategory.congr_hom (h.inr_desc new old he) x
  exact Bool.false_ne_true (hold.symm.trans ((congrArg d hx).trans hnew))

end HigherToposTheory.Examples.SingleCellRefinement
