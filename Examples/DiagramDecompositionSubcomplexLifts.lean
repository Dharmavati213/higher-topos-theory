module

import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

open CategoryTheory HigherToposTheory HigherToposTheory.DiagramDecomposition Opposite SSet
open scoped Simplicial

namespace DiagramDecompositionSubcomplexLiftsExamples

private def edge : SSet.{0} := Δ[1]

private def vertex : edge _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))

private def degenerateEdge : edge _⦋1⦌ := edge.σ 0 vertex

-- The stages are empty, the source vertex subcomplex, and the entire edge.
private def stages : Fin 3 →o edge.Subcomplex where
  toFun i := if i = 0 then ⊥ else if i = 1 then Subcomplex.ofSimplex vertex else ⊤
  monotone' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private theorem degenerateEdge_mem_middle : degenerateEdge ∈ (stages 1).obj (op ⦋1⦌) := by
  change degenerateEdge ∈ (Subcomplex.ofSimplex vertex).obj (op ⦋1⦌)
  exact (Subcomplex.ofSimplex vertex).map (SimplexCategory.σ (0 : Fin 1)).op
    (Subcomplex.mem_ofSimplex_obj vertex)

private theorem stages_cover : (⨆ i, stages i) = ⊤ := by
  apply top_unique
  exact le_iSup stages (2 : Fin 3)

private def middle : ContainingStages stages degenerateEdge := ⟨1, degenerateEdge_mem_middle⟩

private def last : ContainingStages stages degenerateEdge := ⟨2, by trivial⟩

private def liftAt (i : ContainingStages stages degenerateEdge) :
    SimplexLiftCategory (subcomplexDiagram stages) degenerateEdge :=
  (simplexLiftFunctor (subcomplexDiagram stages) degenerateEdge).elementsMk
    i.val ⟨⟨degenerateEdge, i.property⟩, rfl⟩

-- The nonidentity lift arrow from the vertex stage to the edge stage
-- is carried to the inclusion between exactly those stages.
example : ∃ f : liftAt middle ⟶ liftAt last,
    (simplexLiftToContainingStages stages degenerateEdge).map f =
      homOfLE (show middle ≤ last from by decide) := by
  refine ⟨Functor.Elements.homMk (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) ?_, rfl⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl

example :
    degenerateEdge ∉ (stages 0).obj (op ⦋1⦌) ∧
    (degenerateLift (subcomplexDiagram stages) degenerateEdge).ι.IsEquivalence ∧
    IsWeaklyContractible (nerve (SimplexLiftCategory (subcomplexDiagram stages) degenerateEdge)) := by
  have hEmpty : degenerateEdge ∉ (stages 0).obj (op ⦋1⦌) := by
    change degenerateEdge ∉ (⊥ : edge.Subcomplex).obj (op ⦋1⦌)
    simp
  exact ⟨hEmpty, isEquivalence_degenerateSimplexLiftInclusion stages (edge.σ_mem_degenerate 0 vertex),
    isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram stages stages_cover degenerateEdge⟩

example : simplicialGeometricWeakEquivalences
    (nerveMap (degenerateLift (subcomplexDiagram stages) degenerateEdge).ι) := by
  have h := (simplexLiftConditions_subcomplexDiagram_iff stages).2
    (fun _ σ ↦ isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram stages stages_cover σ)
  exact h.2 1 degenerateEdge (edge.σ_mem_degenerate 0 vertex)

end DiagramDecompositionSubcomplexLiftsExamples
