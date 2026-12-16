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

example (z : (Δ[r] : SSet.{u}) ⟶ realizedHomFunctor.obj P) :
    IsConnected (ComparisonFiber (shapedOverCocone necklaceShape P) z) :=
  isConnected_comparisonFiber_shapedOverCocone P z

example (z : (realizedHomFunctor.obj P) _⦋r⦌) (X : FlaggedOver P r z) :
    (FlaggedOver.flankificationAdjunction P r z).counit.app X = X.flankificationι :=
  FlaggedOver.flankificationAdjunction_counit_app X

example (z : (realizedHomFunctor.obj P) _⦋r⦌)
    (h : IsWeaklyContractible (nerve (FlaggedOver.flanked P r z).FullSubcategory)) :
    IsWeaklyContractible (nerve (FlaggedOver P r z)) :=
  FlaggedOver.isWeaklyContractible_nerve_of_flanked h

end

end NecklaceStrictFibersImportTests
