module

import HigherToposTheory.Chapter4.DiagramDecompositionExtension

/-!
Narrow-import witnesses for the first assertion of HTT Proposition 4.2.3.4. Run with
`lake env lean -DwarningAsError=true tests/DiagramDecompositionExtensionImports.lean` after
building the Book.

The module, with the concrete join it imports, supplies the comparison with the Book join, the
simplicial subsets `K_X`, the cells of `K_F` and the extension. This file is itself a module, so
it sees only what the module exports. The examples check that the cells and the inclusions of
the concrete join still compute across the module boundary.
-/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial

universe u

namespace DiagramDecompositionExtensionImportTests

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

-- A simplex of the left factor of the cell of `σ` goes to its image in `K`.
example {n m : ℕ} (σ : ComposableArrows I n) (x : (F.obj (σ.obj 0)).left _⦋m⦌) :
    (cellMap F σ).app (op ⦋m⦌) (concreteJoinInl.app (op ⦋m⦌) x) =
      (prefixInclusion F).app (op ⦋m⦌) ((F.obj (σ.obj 0)).hom.app (op ⦋m⦌) x) := rfl

-- A simplex of `Δ[n]` goes to the chain `σ` reindexed along it.
example {n m : ℕ} (σ : ComposableArrows I n) (y : (Δ[n] : SSet.{u}) _⦋m⦌) :
    (cellMap F σ).app (op ⦋m⦌) (concreteJoinInr.app (op ⦋m⦌) y) =
      (nerveInclusion F).app (op ⦋m⦌) ((nerve I).map (SSet.stdSimplex.objEquiv y).op σ) := rfl

-- `K` lies in every `K_X`.
example (X : (nerve I).Subcomplex) {m : ℕ} (x : K _⦋m⦌) :
    (prefixInclusion F).app (op ⦋m⦌) x ∈ (decompositionSubcomplex F X).obj (op ⦋m⦌) := trivial

example (L Y : SSet.{u}) : IsIso (concreteJoinComparison L Y) := inferInstance

end

end DiagramDecompositionExtensionImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.DiagramDecomposition.joinFamily,
  ``HigherToposTheory.DiagramDecomposition.concreteJoin,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinInl,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinInr,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinMapRight,
  ``HigherToposTheory.DiagramDecomposition.uniqueMixedSimplices_concreteJoin,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinComparison,
  ``HigherToposTheory.DiagramDecomposition.isIso_concreteJoinComparison,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinIso,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinComparison_naturality,
  ``HigherToposTheory.DiagramDecomposition.decompositionSubcomplex,
  ``HigherToposTheory.DiagramDecomposition.decompositionSubcomplex_mono,
  ``HigherToposTheory.DiagramDecomposition.decompositionSubcomplex_top,
  ``HigherToposTheory.DiagramDecomposition.cellMap,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinComparison_cellMap,
  ``HigherToposTheory.DiagramDecomposition.concreteJoinMapRight_vertexZero_cellMap,
  ``HigherToposTheory.DiagramDecomposition.FacesIn,
  ``HigherToposTheory.DiagramDecomposition.cellBoundaryLift,
  ``HigherToposTheory.DiagramDecomposition.cellLift,
  ``HigherToposTheory.DiagramDecomposition.isPushout_cell,
  ``HigherToposTheory.DiagramDecomposition.exists_concreteJoin_extension_zero,
  ``HigherToposTheory.DiagramDecomposition.exists_concreteJoin_extension,
  ``HigherToposTheory.DiagramDecomposition.exists_iSup_desc,
  ``HigherToposTheory.DiagramDecomposition.PartialExtension,
  ``HigherToposTheory.DiagramDecomposition.PartialExtension.exists_le_mem,
  ``HigherToposTheory.DiagramDecomposition.PartialExtension.X_eq_top,
  ``HigherToposTheory.DiagramDecomposition.exists_decomposition_extension,
  ``HigherToposTheory.DiagramDecomposition.exists_decomposition_extension_of_isHInitial]
