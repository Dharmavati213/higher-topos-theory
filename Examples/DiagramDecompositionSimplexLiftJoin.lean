module

import HigherToposTheory.Chapter4.DiagramDecompositionSimplexLiftJoin

open CategoryTheory HigherToposTheory.DiagramDecomposition Opposite SimplexCategory
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (reindex)
open scoped Simplicial

namespace DiagramDecompositionSimplexLiftJoinExamples

noncomputable section

private def collapse : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 0

private def overPoint : Over (Δ[0] : SSet.{0}) :=
  Over.mk (SSet.stdSimplex.σ 0)

private def diagram : ComposableArrows (Over (Δ[0] : SSet.{0})) 1 :=
  ComposableArrows.mk₁ (Over.homMk (U := overPoint) (V := overPoint) collapse
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

private def baseEdge : (Δ[0] : SSet.{0}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0)

private def edge : (Δ[1] : SSet.{0}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 _)

private def firstLift : SimplexLiftCategory diagram baseEdge :=
  (simplexLiftFunctor diagram baseEdge).elementsMk 0 ⟨edge, rfl⟩

private def lastLift : SimplexLiftCategory diagram baseEdge :=
  (simplexLiftFunctor diagram baseEdge).elementsMk 1 ⟨collapse.app _ edge, by
    apply SSet.stdSimplex.ext
    intro j
    exact Subsingleton.elim (α := Fin 1) _ _⟩

private def transition : firstLift ⟶ lastLift :=
  Functor.Elements.homMk (homOfLE (show (0 : Fin 2) ≤ 1 from by decide)) (Subtype.ext rfl)

private def chain := ComposableArrows.mk₁ transition

private abbrev comparison :=
  (concreteJoinIso (Δ[1] : SSet.{0}) (nerve (SimplexLiftCategory diagram baseEdge))).inv ≫
    simplexLiftJoinMap diagram baseEdge

private def keptSuffix := reindex chain (OrderHom.const (Fin 1) (1 : Fin 2))

private def liftIndex := Functor.Elements.π (simplexLiftFunctor diagram baseEdge)

-- The degenerate base edge has a nondegenerate first lift. Keeping only the
-- second suffix vertex moves the first lift along the actual transition.
example :
    comparison.app (op ⦋3⦌) ⟨.mixed 1 1, rfl, (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), chain)⟩ =
      ⟨.mixed 1 1, rfl, ⟨chain ⋙ liftIndex, edge⟩⟩ ∧
    comparison.app (op ⦋2⦌)
        ⟨.mixed 1 0, rfl, (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), keptSuffix)⟩ =
      ⟨.mixed 1 0, rfl, ⟨keptSuffix ⋙ liftIndex, collapse.app _ edge⟩⟩ ∧
    (chain ⋙ liftIndex).obj 0 = 0 ∧ (keptSuffix ⋙ liftIndex).obj 0 = 1 := by
  exact ⟨simplexLiftJoinMap_mixed_fullPrefix diagram baseEdge chain,
    simplexLiftJoinMap_mixed_fullPrefix diagram baseEdge keptSuffix, rfl, rfl⟩

end

end DiagramDecompositionSimplexLiftJoinExamples
