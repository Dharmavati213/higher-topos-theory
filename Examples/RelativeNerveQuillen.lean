module

import HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import LeanFormalizations.Quasicategories.LeftFibrationSmooth

/-! The original relative-nerve maps on a nonidentity indexing arrow. -/

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeNerve Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev B := nerve (Fin 2)
private def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private def chain : ComposableArrows (Fin 2) 1 := ComposableArrows.mk₁ step
private def indexingEdge : (Δ[1] : SSet.{0}) ⟶ B := SSet.yonedaEquiv.symm chain

private def sourceInclusion :
    Over.mk (SSet.stdSimplex.δ (1 : Fin 2) ≫ indexingEdge) ⟶ Over.mk indexingEdge :=
  Over.homMk (SSet.stdSimplex.δ (1 : Fin 2)) rfl

-- A trivial cofibration over the walking arrow induces a weak equivalence
-- even at the target, where the new simplex has a nonconstant base chain.
example :
    simplicialGeometricWeakEquivalences ((leftAdjointFunctor.map sourceInclusion).app (1 : Fin 2)) := by
  apply leftAdjoint_map_covariantHEquivalences
  apply covariantHEquivalences_of_isLeftAnodyne
  apply (isLeftAnodyne_iff_leftAnodyneExtensions _).2
  exact leftAnodyneExtensions_initialEndpoint

private abbrev sharpBase : MarkedSSetOver B := Over.mk (𝟙 (MarkedSSet.sharp.obj B))
private abbrev flatBase : MarkedSSetOver B := MarkedSSetOver.mk (MarkedSSet.flat.obj B) (𝟙 B)

private theorem indexingEdge_not_flat : indexingEdge ∉ (MarkedSSet.flat.obj B).marked := by
  rintro ⟨x, hx⟩
  have h : SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ B) = chain :=
    (congrArg SSet.yonedaEquiv hx).trans (Equiv.apply_symm_apply _ _)
  have h₀ := congrArg (fun σ : ComposableArrows (Fin 2) 1 ↦ σ.obj 0) h
  have h₁ := congrArg (fun σ : ComposableArrows (Fin 2) 1 ↦ σ.obj 1) h
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)

-- Both original units act on the same nondegenerate edge. Its input marking
-- determines whether the terminal value of its image is marked.
example :
    indexingEdge ≫ (markedAdjunction.unit.app sharpBase).left.hom ∈
      (markedRelativeNerveFunctor.obj (markedLeftAdjointFunctor.obj sharpBase)).left.marked ∧
    indexingEdge ≫ (markedAdjunction.unit.app flatBase).left.hom ∉
      (markedRelativeNerveFunctor.obj (markedLeftAdjointFunctor.obj flatBase)).left.marked := by
  exact ⟨(markedAdjunction_unit_edge_mem_iff sharpBase _).2 trivial,
    fun h ↦ indexingEdge_not_flat ((markedAdjunction_unit_edge_mem_iff flatBase _).1 h)⟩

private abbrev D := markedLeftAdjointFunctor.obj sharpBase
private abbrev X : Over B := (MarkedSSet.forgetOver B).obj sharpBase
private def inputAtTarget : LeftAdjointSimplex X 1 (op ⦋1⦌) := ⟨chain, chain, rfl, 𝟙 _⟩

-- The counit on the image of the free target edge retains the original
-- input simplex, including its distinct indexing endpoints.
example :
    let g := markedLeftAdjointFunctor.map (markedAdjunction.unit.app sharpBase)
    let e := ((g ≫ markedAdjunction.counit.app D).app (1 : Fin 2)).hom.app (op ⦋1⦌) inputAtTarget
    e.simplex = chain ∧ e.base.obj 0 ≠ e.base.obj 1 := by
  dsimp only
  erw [markedAdjunction.left_triangle_components]
  exact ⟨rfl, by decide⟩
