module

import HigherToposTheory.Chapter4.CofinalFirstVertex
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
The terminal face of an edge in the walking parallel pair moves its first
vertex. The first-vertex functor must retain the chosen parallel arrow.
The same example checks the projection of a restriction of a lifted chain.
-/

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.CofinalFirstVertex

noncomputable section

private abbrev edge : ComposableArrows WalkingParallelPair 1 :=
  ComposableArrows.mk₁ WalkingParallelPairHom.left

private def chain : CategoryOfSimplices (nerve WalkingParallelPair) :=
  CategoryOfSimplices.mk (n := 1) (SSet.yonedaEquiv.symm edge)

private def terminalFace : CategoryOfSimplices (nerve WalkingParallelPair) :=
  CategoryOfSimplices.mk (SSet.stdSimplex.δ (0 : Fin 2) ≫ chain.simplex)

private def restriction : terminalFace ⟶ chain :=
  CategoryOfSimplices.homMk (SSet.stdSimplex.δ (0 : Fin 2)) rfl

private theorem yoneda_chain :
    (SSet.yonedaEquiv chain.simplex : ComposableArrows WalkingParallelPair 1) = edge :=
  Equiv.apply_symm_apply _ _

private theorem restriction_left :
    (simplexCategoryFirstVertex WalkingParallelPair).map restriction.op ≍
      WalkingParallelPairHom.left := by
  have h := simplexCategoryFirstVertex_map_homMk (x := terminalFace) (y := chain)
    (SimplexCategory.δ (0 : Fin 2)) rfl
  change (simplexCategoryFirstVertex WalkingParallelPair).map restriction.op ≍
    (SSet.yonedaEquiv chain.simplex : ComposableArrows WalkingParallelPair 1).map
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) at h
  rw [yoneda_chain] at h
  exact h

example :
    (simplexCategoryFirstVertex WalkingParallelPair).obj (op terminalFace) =
      WalkingParallelPair.one := by
  rw [simplexCategoryFirstVertex_obj]
  let σ : (Δ[1] : SSet.{0}) ⟶ nerve WalkingParallelPair := chain.simplex
  change (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
    σ) : ComposableArrows WalkingParallelPair 0).obj 0 = _
  have hσ : SSet.yonedaEquiv σ = edge := yoneda_chain
  rw [← SSet.yonedaEquiv_naturality, hσ]
  rfl

example :
    ¬ (simplexCategoryFirstVertex WalkingParallelPair).map restriction.op ≍
      WalkingParallelPairHom.right := by
  intro h
  cases eq_of_heq (restriction_left.symm.trans h)

private abbrev liftedEdge : ComposableArrows (Under WalkingParallelPair.zero) 1 :=
  ComposableArrows.mk₁
    (Under.homMk WalkingParallelPairHom.left (by simp) :
      Under.mk (𝟙 WalkingParallelPair.zero) ⟶ Under.mk WalkingParallelPairHom.left)

private def liftedChain : CategoryOfSimplices (nerve (Under WalkingParallelPair.zero)) :=
  CategoryOfSimplices.mk (n := 1) (SSet.yonedaEquiv.symm liftedEdge)

private def liftedTerminalFace : CategoryOfSimplices (nerve (Under WalkingParallelPair.zero)) :=
  CategoryOfSimplices.mk (SSet.stdSimplex.δ (0 : Fin 2) ≫ liftedChain.simplex)

private def liftedRestriction : liftedTerminalFace ⟶ liftedChain :=
  CategoryOfSimplices.homMk (SSet.stdSimplex.δ (0 : Fin 2)) rfl

example : ((firstVertexUnderComparison WalkingParallelPair.zero).obj (op liftedChain)).hom ≍
    𝟙 WalkingParallelPair.zero := by
  have h := firstVertexUnderComparison_hom liftedChain
  have hs : (SSet.yonedaEquiv liftedChain.simplex :
      ComposableArrows (Under WalkingParallelPair.zero) 1) = liftedEdge :=
    Equiv.apply_symm_apply _ _
  change ((firstVertexUnderComparison WalkingParallelPair.zero).obj (op liftedChain)).hom ≍
    ((SSet.yonedaEquiv liftedChain.simplex :
      ComposableArrows (Under WalkingParallelPair.zero) 1).obj 0).hom at h
  rw [hs] at h
  exact h

example :
    ((firstVertexUnderComparison WalkingParallelPair.zero).map liftedRestriction.op).right.unop.hom.left ≍
      SSet.stdSimplex.δ.{0} (0 : Fin 2) :=
  firstVertexUnderComparison_map_hom_left liftedRestriction

end

end HigherToposTheory.Examples.CofinalFirstVertex
