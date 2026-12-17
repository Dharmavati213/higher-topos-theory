module

import HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin

/-!
Narrow-import witnesses for the identification `K_F ⋆ Δ[m] ≅ K_{F′}`. Run with
`lake env lean -DwarningAsError=true tests/DiagramDecompositionSimplexJoinImports.lean` after
building the Book.

The module alone supplies the inclusion of `Δ[m]` into `K_{F′}`, the coordinate of `K_{F′}`, the
mixed simplices and the comparison with its inverse. This file is itself a module, so it sees
only what the module exports. The examples check that the inclusion and the chain `[m]` still
compute across the module boundary.
-/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.DiagramDecomposition
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape reindex)
open scoped Simplicial

universe u

namespace DiagramDecompositionSimplexJoinImportTests

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (m : ℕ) (F : I ⥤ Over K)

-- A simplex of `Δ[m]` goes to the chain `[m]` reindexed along it.
example {n : ℕ} (y : (Δ[m] : SSet.{u}) _⦋n⦌) :
    (ordinalInclusion m F).app (op ⦋n⦌) y =
      ⟨.rightOnly n, Nat.zero_add _, reindex (ordinalChain m) (SSet.stdSimplex.asOrderHom y)⟩ :=
  rfl

example (j : Fin (m + 1)) : (ordinalChain (I := I) m).obj j = .right ⟨j⟩ := rfl

example : IsIso (joinComparison m F) := inferInstance

end

end DiagramDecompositionSimplexJoinImportTests

example : List Lean.Name := [
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.shape_eq_mixed,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.lt_frontCount_iff_of_restrict,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.restrict_inl_splitSuffix,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.restrict_inr_splitSuffix,
  ``HigherToposTheory.DiagramDecomposition.chainMap_app_heq,
  ``HigherToposTheory.DiagramDecomposition.ordinalULift,
  ``HigherToposTheory.DiagramDecomposition.ordinalChain,
  ``HigherToposTheory.DiagramDecomposition.joinLabel,
  ``HigherToposTheory.DiagramDecomposition.joinLabel_mono,
  ``HigherToposTheory.DiagramDecomposition.exists_comp_inclLeft,
  ``HigherToposTheory.DiagramDecomposition.exists_reindex_ordinalChain,
  ``HigherToposTheory.DiagramDecomposition.existsUnique_joinChain,
  ``HigherToposTheory.DiagramDecomposition.joinChain,
  ``HigherToposTheory.DiagramDecomposition.reindex_inl'_joinChain,
  ``HigherToposTheory.DiagramDecomposition.reindex_inr'_joinChain,
  ``HigherToposTheory.DiagramDecomposition.eq_joinChain,
  ``HigherToposTheory.DiagramDecomposition.joinChain_obj_zero,
  ``HigherToposTheory.DiagramDecomposition.joinChain_mem_joinBoundary_iff,
  ``HigherToposTheory.DiagramDecomposition.ordinalInclusion,
  ``HigherToposTheory.DiagramDecomposition.joinVertex,
  ``HigherToposTheory.DiagramDecomposition.joinVertexLabel,
  ``HigherToposTheory.DiagramDecomposition.joinVertex_map,
  ``HigherToposTheory.DiagramDecomposition.joinVertex_rightOnly,
  ``HigherToposTheory.DiagramDecomposition.joinVertexLabel_vertex,
  ``HigherToposTheory.DiagramDecomposition.joinVertexLabel_leftOnly,
  ``HigherToposTheory.DiagramDecomposition.exists_inl'_or_inr',
  ``HigherToposTheory.DiagramDecomposition.joinVertexLabel_mixed_inl,
  ``HigherToposTheory.DiagramDecomposition.joinVertex_mixed_inr,
  ``HigherToposTheory.DiagramDecomposition.joinVertexLabel_mono,
  ``HigherToposTheory.DiagramDecomposition.joinCoordinate,
  ``HigherToposTheory.DiagramDecomposition.joinVertexLabel_of_comp_joinCoordinate,
  ``HigherToposTheory.DiagramDecomposition.joinDiagramHom_map_comp_joinCoordinate,
  ``HigherToposTheory.DiagramDecomposition.ordinalInclusion_comp_joinCoordinate,
  ``HigherToposTheory.DiagramDecomposition.exists_eq_comp_joinDiagramHom_map,
  ``HigherToposTheory.DiagramDecomposition.exists_eq_comp_ordinalInclusion,
  ``HigherToposTheory.DiagramDecomposition.comp_inclLeft_injective,
  ``HigherToposTheory.DiagramDecomposition.mono_joinDiagramHom_map,
  ``HigherToposTheory.DiagramDecomposition.mono_ordinalInclusion,
  ``HigherToposTheory.DiagramDecomposition.splice,
  ``HigherToposTheory.DiagramDecomposition.splice_restrict_inl,
  ``HigherToposTheory.DiagramDecomposition.splice_restrict_inr,
  ``HigherToposTheory.DiagramDecomposition.eq_splice,
  ``HigherToposTheory.DiagramDecomposition.existsUnique_splice,
  ``HigherToposTheory.DiagramDecomposition.splice_mem_joinBoundary_iff,
  ``HigherToposTheory.DiagramDecomposition.uniqueMixedSimplices_joinDiagram,
  ``HigherToposTheory.DiagramDecomposition.joinComparison,
  ``HigherToposTheory.DiagramDecomposition.simplicialJoinInl_joinComparison,
  ``HigherToposTheory.DiagramDecomposition.simplicialJoinInr_joinComparison,
  ``HigherToposTheory.DiagramDecomposition.isIso_joinComparison,
  ``HigherToposTheory.DiagramDecomposition.simplexJoinIso,
  ``HigherToposTheory.DiagramDecomposition.map_prefixInclusion_joinComparison]
