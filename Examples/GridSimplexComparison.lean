module

import HigherToposTheory.Chapter1.GridSimplexComparison
import all HigherToposTheory.Chapter1.RealizedBooleanCube

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RealizedGrid
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace GridSimplexComparisonExamples

-- The comparison of the empty boundaries in dimension zero is already
-- an isomorphism of simplicial sets before passing to the homotopy category.
example (n : ℕ) : IsIso (gridBoundaryToSimplexBoundary.{0} n 0) :=
  isIso_of_isInitial Subcomplex.isInitialBot (by rw [boundary_zero]; exact Subcomplex.isInitialBot) _

-- On the two-dimensional grid, test the lower face in coordinate zero and the
-- upper face in coordinate one on the actual images of arbitrary face simplices.
example (n : ℕ) (x : (cubicalGrid.{0} n 1) _⦋1⦌) :
    ULift.up (0 : Fin 2) ∉ ((gridFace n 1 0 false ≫ gridToBooleanCube n 2).app (op ⦋1⦌) x).obj 1 ∧
    ULift.up (1 : Fin 2) ∈ ((gridFace n 1 1 true ≫ gridToBooleanCube n 2).app (op ⦋1⦌) x).obj 0 := by
  have h := (preservesGridFaces_succ _).1 (gridToBooleanCube_preservesGridFaces.{0} n 2)
  have hLower := (RealizedBooleanCube.mem_face 0 false).1 (h 0 false _ ⟨x, rfl⟩) 1
  have hUpper := (RealizedBooleanCube.mem_face 1 true).1 (h 1 true _ ⟨x, rfl⟩) 0
  exact ⟨fun hx ↦ Bool.false_ne_true (hLower.mp hx), hUpper.mpr rfl⟩

-- The literal pair map for the square gives both inverted maps and
-- commutes with the boundary inclusions in the homotopy category.
example (n : ℕ) :
    IsIso (toKanHomotopyCategory.map (gridToSimplex.{0} n 2)) ∧
      IsIso (toKanHomotopyCategory.map (gridBoundaryToSimplexBoundary.{0} n 2)) ∧
      CommSq (toKanHomotopyCategory.map (gridBoundaryToSimplexBoundary.{0} n 2))
        (toKanHomotopyCategory.map (gridBoundary n 2).ι)
        (toKanHomotopyCategory.map (boundary 2).ι)
        (toKanHomotopyCategory.map (gridToSimplex.{0} n 2)) := by
  refine ⟨gridToSimplex_isIso_kanClass n 2, gridBoundaryToSimplexBoundary_isIso_kanClass n 2, ⟨?_⟩⟩
  rw [← Functor.map_comp, ← Functor.map_comp, gridBoundaryToSimplexBoundary_ι]

end GridSimplexComparisonExamples
