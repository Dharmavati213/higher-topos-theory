import HigherToposTheory.Chapter4.DiagramDecompositionSimplexLifts

/-!
The walking-arrow diagram over Δ[0] has a Δ[1] over each object. Its transition
collapses the edge to a vertex. A chain in the simplex-lift category can start
with a nondegenerate lift and end with a degenerate lift of the same base simplex.
-/

open CategoryTheory HigherToposTheory.DiagramDecomposition Opposite
open scoped Simplicial

noncomputable section

private def collapse : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 0

private def sourceOverPoint : Over (Δ[0] : SSet.{0}) :=
  Over.mk (SSet.stdSimplex.σ 0)

private def diagram : ComposableArrows (Over (Δ[0] : SSet.{0})) 1 :=
  ComposableArrows.mk₁ (Over.homMk (U := sourceOverPoint) (V := sourceOverPoint) collapse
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

private def arrow : firstLift ⟶ lastLift :=
  Functor.Elements.homMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (Subtype.ext rfl)

private def chain := ComposableArrows.mk₁ arrow

-- The first and last lifts of the same base simplex have different degeneracy.
example : ¬ degenerateLift diagram baseEdge (chain.obj 0) ∧
    degenerateLift diagram baseEdge (chain.obj 1) := by
  constructor
  · exact SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  · change collapse.app _ edge ∈ (Δ[1] : SSet.{0}).degenerate 1
    exact SSet.σ_mem_degenerate (Δ[1] : SSet.{0}) 0 (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0))

-- Keeping the second suffix vertex moves the first lift to the collapsed edge.
example :
    HEq (((simplexLiftChainEquiv diagram baseEdge 1) chain).val.restrict OrderHom.id
      (OrderHom.const (Fin 1) (1 : Fin 2))).lift (collapse.app _ edge) := by
  rw [← simplexLiftChainEquiv_reindex diagram]
  rfl
