module

import HigherToposTheory.Chapter2.NerveCategoryOfElements

/-!
Transport over `0 ⟶ 1` in an ordinary nerve can carry one fiber element to another.
The strict fiber retains both choices in every degree.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.NerveCategoryOfElements

private abbrev flipDiagram : Fin 2 ⥤ Type :=
  ComposableArrows.mk₁ (↾Bool.not)

private abbrev step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

example : elementsEdgeLift flipDiagram step false ≫ nerveMap (Functor.Elements.π flipDiagram) =
    NerveSimplices.edge step :=
  elementsEdgeLift_projection _ _ _

example : SSet.stdSimplex.δ (1 : Fin 2) ≫ elementsEdgeLift flipDiagram step false =
    NerveSimplices.point (flipDiagram.elementsMk 0 false) :=
  elementsEdgeLift_source _ _ _

example : SSet.stdSimplex.δ (0 : Fin 2) ≫ elementsEdgeLift flipDiagram step false =
    NerveSimplices.point (flipDiagram.elementsMk 1 true) :=
  elementsEdgeLift_target _ _ _

example : SSet.stdSimplex.δ (0 : Fin 2) ≫ elementsEdgeLift flipDiagram step true =
    NerveSimplices.point (flipDiagram.elementsMk 1 false) :=
  elementsEdgeLift_target _ _ _

private noncomputable abbrev fiberTwoSimplex (b : Bool) :=
  (elementsStrictFiberIso flipDiagram 1).inv.app (op ⦋2⦌) (ULift.up b)

example : fiberTwoSimplex false ≠ fiberTwoSimplex true := by
  intro h
  have heq := congrArg
    (fun s ↦ (elementsStrictFiberIso flipDiagram 1).hom.app (op ⦋2⦌) s) h
  have hcomp := ConcreteCategory.congr_hom
    (congrArg (fun m ↦ m.app (op ⦋2⦌)) (elementsStrictFiberIso flipDiagram 1).inv_hom_id)
  have hfalse := hcomp (ULift.up false)
  have htrue := hcomp (ULift.up true)
  change _ = ULift.up false at hfalse
  change _ = ULift.up true at htrue
  exact Bool.false_ne_true (congrArg ULift.down (hfalse.symm.trans (heq.trans htrue)))

example :
    ((pullback.fst (nerveMap (Functor.Elements.π flipDiagram))
      (NerveSimplices.point (1 : Fin 2))).app (op ⦋2⦌) (fiberTwoSimplex true)).obj 2 =
        flipDiagram.elementsMk 1 true := by
  have heq := congrArg
    (fun m : elementsConstant flipDiagram 1 ⟶ nerve flipDiagram.Elements ↦
      m.app (op ⦋2⦌) (ULift.up true))
    (elementsStrictFiberIso_inv_fst flipDiagram 1)
  exact congrArg (fun s : (nerve flipDiagram.Elements) _⦋2⦌ ↦ s.obj 2) heq

example :
    ((elementsCoyonedaEquivUnder (0 : Fin 2)).functor.obj
      ((coyoneda.obj (op (0 : Fin 2))).elementsMk 1 step)).hom = step :=
  rfl

end HigherToposTheory.Examples.NerveCategoryOfElements
