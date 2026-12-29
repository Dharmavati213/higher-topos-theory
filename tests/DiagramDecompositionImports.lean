module

import HigherToposTheory.Chapter4.DiagramDecomposition

/-!
Narrow-import witnesses for HTT Notation 4.2.3.1 and Remark 4.2.3.2.

The module alone supplies `K_F` with its simplices, the projection to `Δ¹` and its two fibres,
the vertices `X_I`, the maps `π'_I` and the comparison with the right cone. This file is itself a
module, so it sees only what the module exports. The examples check that the simplices of the
inclusions and of the projection still compute across the module boundary.
-/

open CategoryTheory Opposite HigherToposTheory.DiagramDecomposition
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape)
open scoped Simplicial

universe u

namespace DiagramDecompositionImportTests

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

example {n : ℕ} (x : K _⦋n⦌) :
    (prefixInclusion F).app (op ⦋n⦌) x = ⟨.leftOnly n, rfl, x⟩ := rfl

example {n : ℕ} (c : ComposableArrows I n) :
    (projection F).app _ ((nerveInclusion F).app (op ⦋n⦌) c) = SSet.stdSimplex.objMk₁ 0 := rfl

example (i : I) : vertex F i = ⟨.rightOnly 0, rfl, ComposableArrows.mk₀ i⟩ := rfl

-- Remark 4.2.3.2: the normal form keeps the chain and the first lift.
example {k l : ℕ} (e : PrintedMixed F k l) :
    printedMixedEquiv F k l e = ⟨e.chain, e.lifts 0⟩ := rfl

example (K : SSet.{u}) : IsIso (coneComparison K) := inferInstance

example : Mono (prefixInclusion F) := inferInstance

example : Mono (nerveInclusion F) := inferInstance

end

end DiagramDecompositionImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.DiagramDecomposition.CutFamily.toSSet,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.projection,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.restrict_of_operator,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.lt_frontCount_restrict,
  ``HigherToposTheory.DiagramDecomposition.CutFamily.Simplex.lt_frontCount_iff_of_restrict,
  ``HigherToposTheory.DiagramDecomposition.chainMap_app_heq,
  ``HigherToposTheory.DiagramDecomposition.MixedData,
  ``HigherToposTheory.DiagramDecomposition.cutFamily,
  ``HigherToposTheory.DiagramDecomposition.decompositionSSet,
  ``HigherToposTheory.DiagramDecomposition.PrintedMixed,
  ``HigherToposTheory.DiagramDecomposition.printedMixedEquiv,
  ``HigherToposTheory.DiagramDecomposition.PrintedSimplex,
  ``HigherToposTheory.DiagramDecomposition.printedSimplexEquiv,
  ``HigherToposTheory.DiagramDecomposition.projection,
  ``HigherToposTheory.DiagramDecomposition.prefixInclusion,
  ``HigherToposTheory.DiagramDecomposition.nerveInclusion,
  ``HigherToposTheory.DiagramDecomposition.vertex,
  ``HigherToposTheory.DiagramDecomposition.projection_app_eq_const_zero_iff,
  ``HigherToposTheory.DiagramDecomposition.projection_app_eq_const_one_iff,
  ``HigherToposTheory.DiagramDecomposition.prefixInclusion_comp_projection,
  ``HigherToposTheory.DiagramDecomposition.nerveInclusion_comp_projection,
  ``HigherToposTheory.DiagramDecomposition.exists_eq_comp_prefixInclusion,
  ``HigherToposTheory.DiagramDecomposition.exists_eq_comp_nerveInclusion,
  ``HigherToposTheory.DiagramDecomposition.restrict_inl_mixed,
  ``HigherToposTheory.DiagramDecomposition.restrict_inr_mixed,
  ``HigherToposTheory.DiagramDecomposition.DiagramHom.map,
  ``HigherToposTheory.DiagramDecomposition.DiagramHom.map_id,
  ``HigherToposTheory.DiagramDecomposition.DiagramHom.map_comp,
  ``HigherToposTheory.DiagramDecomposition.DiagramHom.prefixInclusion_comp_map,
  ``HigherToposTheory.DiagramDecomposition.DiagramHom.nerveInclusion_comp_map,
  ``HigherToposTheory.DiagramDecomposition.DiagramHom.map_vertex,
  ``HigherToposTheory.DiagramDecomposition.uniqueMixedSimplices_pointDiagram,
  ``HigherToposTheory.DiagramDecomposition.coneComparison,
  ``HigherToposTheory.DiagramDecomposition.isIso_coneComparison,
  ``HigherToposTheory.DiagramDecomposition.coneMap,
  ``HigherToposTheory.DiagramDecomposition.simplicialRightConeDiagram_coneMap,
  ``HigherToposTheory.DiagramDecomposition.coneMap_vertex,
  ``HigherToposTheory.DiagramDecomposition.coneMap_pointDiagram]
