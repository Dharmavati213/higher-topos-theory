module

import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint

/-! The original unit and counit over the walking arrow. -/

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeNerve Opposite
open scoped Simplicial

noncomputable section

private def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private def indexEdge : ComposableArrows (Fin 2) 1 := ComposableArrows.mk₁ step

/-- The face selecting the source of the walking arrow. -/
private def sourceFace : ⦋0⦌ ⟶ ⦋1⦌ := prefixInclusion (by decide)

private abbrev X : Over (nerve (Fin 2)) := Over.mk (𝟙 _)

private def unitEdge : Simplex (leftAdjointObj X) 1 :=
  ((adjunction (C := Fin 2)).unit.app X).left.app (op ⦋1⦌) indexEdge

-- The unit lies over the actual nonconstant edge.
example : unitEdge.base = indexEdge ∧ unitEdge.base.obj 0 ≠ unitEdge.base.obj 1 :=
  ⟨rfl, by decide⟩

-- The source face of the last value carries the nonidentity arrow. At the
-- source, the first value carries the identity until the diagram acts by step.
example :
    let diagram := leftAdjointFunctor.obj X
    let source := SSet.yonedaEquiv (unitEdge.value (0 : Fin 2))
    let target := SSet.yonedaEquiv (unitEdge.value (1 : Fin 2))
    ((diagram.obj 1).map sourceFace.op target : LeftAdjointSimplex X 1 (op ⦋0⦌)) =
      (diagram.map step).app (op ⦋0⦌) source ∧
    ((diagram.obj 1).map sourceFace.op target : LeftAdjointSimplex X 1 (op ⦋0⦌)).hom = step := by
  refine ⟨?_, rfl⟩
  have h : SSet.stdSimplex.map sourceFace ≫ unitEdge.value (1 : Fin 2) =
      unitEdge.value (0 : Fin 2) ≫ (leftAdjointObj X).map step :=
    unitEdge.compatible (show (0 : Fin 2) ≤ 1 by decide)
  exact (SSet.yonedaEquiv_naturality _ _).trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_comp _ _))

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool

private def family : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const true : Point ⟶ Two)

private def liftedEdge : Simplex family 1 where
  base := indexEdge
  value
    | ⟨0, _⟩ => SSet.const PUnit.unit
    | ⟨1, _⟩ => SSet.const true
  compatible {i j} _ := by
    fin_cases i <;> fin_cases j <;> rfl

private def freeEdge :
    LeftAdjointSimplex (relativeNerveFunctor.obj family) 1 (op ⦋1⦌) :=
  ⟨liftedEdge, indexEdge, rfl, 𝟙 _⟩

-- On the source face the counit sends the unique source vertex through step.
-- Taking the source face after applying the counit gives the same true vertex.
example :
    let ε := ((adjunction (C := Fin 2)).counit.app family).app (1 : Fin 2)
    let D := leftAdjointFunctor.obj (relativeNerveFunctor.obj family)
    ε.app (op ⦋0⦌) ((D.obj 1).map sourceFace.op freeEdge) = true ∧
      (family.obj 1).map sourceFace.op (ε.app (op ⦋1⦌) freeEdge) = true := by
  exact ⟨rfl, rfl⟩

private def otherFamily : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const false : Point ⟶ Two)

private def flipFamily : family ⟶ otherFamily :=
  ComposableArrows.homMk₁ (𝟙 Point) ((SimplicialObject.const Type).map (↾Bool.not)) rfl

-- Both routes around the counit square use the original relative nerve map.
-- On the edge, the transformation changes the terminal value to false.
example :
    let ε := (adjunction (C := Fin 2)).counit
    let mapped := leftAdjointFunctor.map (relativeNerveFunctor.map flipFamily)
    ((mapped ≫ ε.app otherFamily).app (1 : Fin 2)).app (op ⦋1⦌) freeEdge = false ∧
      ((ε.app family ≫ flipFamily).app (1 : Fin 2)).app (op ⦋1⦌) freeEdge = false := by
  exact ⟨rfl, rfl⟩
