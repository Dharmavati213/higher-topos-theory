module

import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory LeanFormalizations.Quasicategories Opposite SSet
open HigherToposTheory (rightMappingSpacePostcompose_comp_in_homotopyCategory
  rightMappingSpacePostcompose_id_in_homotopyCategory rightMappingSpacePostcompose_naturality_in_homotopyCategory)
open scoped Simplicial

namespace AdjunctionMappingSpaceCompositionExamples

private abbrev triangle := (Δ[2] : SSet.{0})
private abbrev vertex (i : Fin 3) : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def edge₀₁ : Edge (vertex 0) (vertex 1) :=
  Edge.mk (stdSimplex.edge 2 0 1 (by decide)) (by decide) (by decide)

private def edge₁₂ : Edge (vertex 1) (vertex 2) :=
  Edge.mk (stdSimplex.edge 2 1 2 (by decide)) (by decide) (by decide)

private def edge₀₂ : Edge (vertex 0) (vertex 2) :=
  Edge.mk (stdSimplex.edge 2 0 2 (by decide)) (by decide) (by decide)

private def triangleFaces : Edge.CompStruct edge₀₁ edge₁₂ edge₀₂ :=
  Edge.CompStruct.mk (yonedaEquiv (𝟙 triangle)) (by decide) (by decide) (by decide)

/-- The long side of the standard triangle gives the composite of its two short sides. -/
example :
    toKanHomotopyCategory.map (rightMappingSpacePostcompose (vertex 0) edge₀₁) ≫
        toKanHomotopyCategory.map (rightMappingSpacePostcompose (vertex 0) edge₁₂) =
      toKanHomotopyCategory.map (rightMappingSpacePostcompose (vertex 0) edge₀₂) :=
  rightMappingSpacePostcompose_comp_in_homotopyCategory _ triangleFaces

private abbrev collapse : triangle ⟶ (Δ[1] : SSet.{0}) := stdSimplex.σ (0 : Fin 2)

/-- Collapsing the first edge of the triangle makes its postcomposition invisible. -/
example :
    toKanHomotopyCategory.map (rightMappingSpaceMap collapse (vertex 0) (vertex 0)) =
      toKanHomotopyCategory.map (rightMappingSpacePostcompose (vertex 0) edge₀₁) ≫
        toKanHomotopyCategory.map (rightMappingSpaceMap collapse (vertex 0) (vertex 1)) := by
  have h := rightMappingSpacePostcompose_naturality_in_homotopyCategory collapse (vertex 0) edge₀₁
  let v := collapse.app (op ⦋0⦌) (vertex 0)
  let e : Edge v v := edge₀₁.map collapse
  have he : e = Edge.id v := by
    apply Edge.ext
    decide
  change _ ≫ toKanHomotopyCategory.map (rightMappingSpacePostcompose v e) = _ at h
  rw [he, rightMappingSpacePostcompose_id_in_homotopyCategory, Category.comp_id] at h
  exact h

end AdjunctionMappingSpaceCompositionExamples
