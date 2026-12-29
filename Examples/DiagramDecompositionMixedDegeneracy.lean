module

import HigherToposTheory.Chapter4.DiagramDecompositionMixedDegeneracy

open CategoryTheory HigherToposTheory.DiagramDecomposition Opposite SimplexCategory SSet
open scoped Simplicial

namespace DiagramDecompositionMixedDegeneracyExamples

noncomputable section

private abbrev point : SSet.{0} := Δ[0]

private abbrev terminalIndex : Discrete PUnit.{1} := ⟨⟨⟩⟩

private def pointVertex : point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private def prefixDegenerate : MixedData (pointDiagram point) 1 0 :=
  ⟨ComposableArrows.mk₀ terminalIndex, point.σ 0 pointVertex⟩

private def suffixDegenerate : MixedData (pointDiagram point) 0 1 :=
  ⟨ComposableArrows.mk₁ (𝟙 terminalIndex), pointVertex⟩

private abbrev edgeOverPoint : Discrete PUnit.{1} ⥤ Over point :=
  Functor.fromPUnit (Over.mk (SSet.stdSimplex.σ 0 : (Δ[1] : SSet.{0}) ⟶ point))

private def liftedEdge : MixedData edgeOverPoint 1 0 :=
  ⟨ComposableArrows.mk₀ terminalIndex, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩

-- The two blocks can degenerate separately. A degenerate base edge can
-- also have a nondegenerate mixed simplex when its first lift is an edge.
example :
    prefixDegenerate.simplex ∈ (decompositionSSet (pointDiagram point)).degenerate 2 ∧
    suffixDegenerate.simplex ∈ (decompositionSSet (pointDiagram point)).degenerate 2 ∧
    liftedEdge.base ∈ point.degenerate 1 ∧
    liftedEdge.simplex ∈ (decompositionSSet edgeOverPoint).nonDegenerate 2 := by
  have hBase : liftedEdge.base ∈ point.degenerate 1 := by
    have h : liftedEdge.base = point.σ 0 pointVertex := by
      apply stdSimplex.ext
      intro j
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [h]
    exact point.σ_mem_degenerate 0 pointVertex
  refine ⟨prefixDegenerate.degenerate_simplex_of_degenerate_lift (point.σ_mem_degenerate 0 pointVertex),
    suffixDegenerate.degenerate_simplex_of_degenerate_chain ?_, hBase,
    liftedEdge.simplex_mem_nonDegenerate_iff.2 ⟨stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1, ?_⟩⟩
  · have hChain :
        (nerve (Discrete PUnit.{1})).σ 0 (ComposableArrows.mk₀ terminalIndex) = suffixDegenerate.chain :=
      ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    rw [← hChain]
    exact (nerve (Discrete PUnit.{1})).σ_mem_degenerate 0 _
  · rw [SSet.nonDegenerate_zero]
    trivial

end

end DiagramDecompositionMixedDegeneracyExamples
