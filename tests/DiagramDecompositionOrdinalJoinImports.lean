module

import HigherToposTheory.Chapter4.DiagramDecompositionOrdinalJoin

/-!
Narrow-import witnesses for the extension step towards the second assertion of HTT Proposition
4.2.3.4, together with the modules it builds on. Run with
`lake env lean -DwarningAsError=true tests/DiagramDecompositionOrdinalJoinImports.lean` after
building the Book.

The module alone supplies the diagram `F′` on `I ⋆ [m]`, the subset `X₀` and the extension from
`K′_{X₀}`, and through its imports the concrete join and the generalized stages of the first
assertion. This file is itself a module, so it sees only what the modules export. The examples
check that `F′`, its inclusion and the faces of mixed simplices still compute across the module
boundary.
-/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.DiagramDecomposition
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape)
open scoped Simplicial

universe u

namespace DiagramDecompositionOrdinalJoinImportTests

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K) (m : ℕ)

-- `F′` is `F` on `I` and `K` over itself on `[m]`.
example (i : I) : (joinDiagram m F).obj (.left i) = F.obj i := rfl

example (j : ULift.{u} (Fin (m + 1))) : (joinDiagram m F).obj (.right j) = Over.mk (𝟙 K) := rfl

-- The inclusion of `F` into `F′` keeps a chain of `I` as a chain of `I ⋆ [m]`.
example {n : ℕ} (c : ComposableArrows I n) :
    (joinDiagramHom m F).map.app (op ⦋n⦌) ((nerveInclusion F).app (op ⦋n⦌) c) =
      (nerveInclusion (joinDiagram m F)).app (op ⦋n⦌) (c ⋙ Join.inclLeft _ _) := rfl

-- The prefix-face operator acts on the concrete join by the left factor.
example (L Y : SSet.{u}) (x : L _⦋0⦌) (y : Y _⦋0⦌) :
    (joinFamily L Y).act (CutFamily.inlOperator 0 0) (x, y) = L.map (𝟙 ⦋0⦌).op x := rfl

example (L Y : SSet.{u}) (x : L _⦋0⦌) (y : Y _⦋0⦌) :
    (joinFamily L Y).act (CutFamily.inrOperator 0 0) (x, y) = Y.map (𝟙 ⦋0⦌).op y := rfl

end

end DiagramDecompositionOrdinalJoinImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.restrict_leftOnly,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.restrict_rightOnly,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.inlOperator,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.inrOperator,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.restrict_inl_mixed,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.restrict_inr_mixed,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.projection_app_leftOnly,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.projection_app_rightOnly,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.exists_leftOnly_of_comp_projection,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.exists_rightOnly_of_comp_projection,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinInl_comp_inv,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinInr_comp_inv,
  ``HigherToposTheory.DiagramDecomposition.app_mixed_restrict_inl,
  ``HigherToposTheory.DiagramDecomposition.app_mixed_restrict_inr,
  ``HigherToposTheory.DiagramDecomposition.RightIn,
  ``HigherToposTheory.DiagramDecomposition.exists_concreteJoinMapRight_eq,
  ``HigherToposTheory.DiagramDecomposition.mono_concreteJoinMapRight,
  ``HigherToposTheory.DiagramDecomposition.decompositionSubcomplex_bot,
  ``HigherToposTheory.DiagramDecomposition.vertexDiagram,
  ``HigherToposTheory.DiagramDecomposition.vertexDiagram_homOfLE,
  ``HigherToposTheory.DiagramDecomposition.PartialExtension.prefix_g,
  ``HigherToposTheory.DiagramDecomposition.PartialExtension.initial,
  ``HigherToposTheory.DiagramDecomposition.PartialExtension.bddAbove,
  ``HigherToposTheory.DiagramDecomposition.exists_decompositionSubcomplex_extension,
  ``HigherToposTheory.DiagramDecomposition.exists_decompositionSubcomplex_extension_of_vertices,
  ``HigherToposTheory.DiagramDecomposition.JoinOrdinal,
  ``HigherToposTheory.DiagramDecomposition.joinBoundary,
  ``HigherToposTheory.DiagramDecomposition.mk₀_mem_joinBoundary,
  ``HigherToposTheory.DiagramDecomposition.exists_obj_zero_eq_left,
  ``HigherToposTheory.DiagramDecomposition.joinDiagram,
  ``HigherToposTheory.DiagramDecomposition.joinDiagramHom,
  ``HigherToposTheory.DiagramDecomposition.range_joinDiagramHom_map_le,
  ``HigherToposTheory.DiagramDecomposition.cellMap_joinDiagram_left,
  ``HigherToposTheory.DiagramDecomposition.vertexDiagram_joinDiagram_left,
  ``HigherToposTheory.DiagramDecomposition.exists_joinDiagram_extension]
