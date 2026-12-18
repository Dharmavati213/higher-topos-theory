module

import HigherToposTheory.Chapter4.NecklaceStrictFibers

/-!
Narrow-import witnesses for the strict fibres of the necklace cocone as flagged necklaces. Run
with `lake env lean -DwarningAsError=true tests/NecklaceStrictFibersImports.lean` after building
the Book.

The module alone supplies the category of flagged necklaces over a doubly pointed simplicial
set representing a simplex, its equivalence with the strict fibre, the connectedness of strict
fibres of colimit cocones and the coreflection onto the flanked part. This file is itself a
module, so the checks by `rfl` use only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open DoublyPointedSSet (realizedHomFunctor)
open scoped Simplicial

universe u

namespace NecklaceStrictFibersImportTests
noncomputable section

variable (P : DoublyPointedSSet.{u}) {r : ℕ}

example : Cocone.mk _ (shapedOverCocone necklaceShape P) =
    necklaceHomCocone P.toSSet P.src P.tgt :=
  rfl

example (z : (Δ[r] : SSet.{u}) ⟶ realizedHomFunctor.obj P) :
    (FlaggedOver.toComparisonFiber P r z).IsEquivalence :=
  inferInstance

end

end NecklaceStrictFibersImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isConnected_comparisonFiber_shapedOverCocone,
  ``HigherToposTheory.FlaggedOver.flankificationAdjunction_counit_app,
  ``HigherToposTheory.FlaggedOver.isWeaklyContractible_nerve_of_flanked]
