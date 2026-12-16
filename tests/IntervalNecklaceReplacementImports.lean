module
import HigherToposTheory.Chapter4.IntervalNecklaceReplacement

/-!
Narrow-import witnesses for HHR Proposition 6.9 for the intervals and for necklaces. Run with
`lake env lean -DwarningAsError=true tests/IntervalNecklaceReplacementImports.lean` after
building the Book.

The module alone supplies the unconditional statement for the family of intervals and the
specialization to necklaces with `hreal` discharged, together with the families `intervalShape`
and `necklaceShape`. This file is itself a module, so it sees only what the module exports.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace IntervalNecklaceReplacementImportTests

variable (S : SSet.{u}) [S.Quasicategory] (s t : S _⦋0⦌)

example :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget intervalShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape S s t

example (hNec : ∀ X : DoublyPointedSSet.{u}, X.toSSet.Quasicategory →
      IsCategoricalInterval X.toSSet X.src X.tgt →
        IsWeaklyContractible (nerve (ShapedOver necklaceShape X)))
    (hfib : ∀ n : ℕ,
      IsWeaklyContractible (nerve (ShapedOver necklaceShape (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget necklaceShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape S s t hNec hfib

end IntervalNecklaceReplacementImportTests
