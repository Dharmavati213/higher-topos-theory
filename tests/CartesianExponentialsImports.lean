import HigherToposTheory.Chapter3.CartesianExponentials

/-!
Narrow-import regressions for HTT Proposition 3.1.2.1. Run with
`lake env lean -DwarningAsError=true tests/CartesianExponentialsImports.lean` after building the
Book.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace CartesianExponentialsImportTests

noncomputable section

/-! Evaluation at a vertex. -/

/-! Proposition 3.1.2.1. -/

/-! The marked route. -/

example (K : SSet.{u}) {Y Y' : MarkedSSet.{u}} (q : Y ⟶ Y') :
    Arrow.mk ((ihom (flat.obj K)).map q) ≅ Arrow.mk (flatExpMap K q) :=
  ihomFlatArrowIso K q

example (K S : SSet.{u}) : flatExp K (sharp.obj S) ≅ sharp.obj ((ihom K).obj S) :=
  flatExpSharpIso K S

end

end CartesianExponentialsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.comp_evalAtVertex,
  ``HigherToposTheory.ihom_map_comp_evalAtVertex,
  ``HigherToposTheory.isCartesianFibration_ihom_map,
  ``HigherToposTheory.isCartesianEdge_ihom_map_iff,
  ``HigherToposTheory.MarkedSSet.rlp_markedAnodyne_flatExp_natural,
  ``HigherToposTheory.MarkedSSet.rlp_markedAnodyne_flatExpMap,
  ``HigherToposTheory.MarkedSSet.isMarkedTensorHom_flat_sharp_iff]
