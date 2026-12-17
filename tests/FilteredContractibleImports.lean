module
import HigherToposTheory.Chapter5.FilteredContractible

/-!
Import checks for HTT Lemma 5.3.1.20.
See `Examples/DirectedPosetNerve.lean` for witnesses.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace FilteredContractibleImportTests

example {C : SSet.{u}} (hC : IsFiltered C) : IsWeaklyContractible C :=
  hC.isWeaklyContractible

example {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ) :
    IsWeaklyContractible C :=
  hC.isWeaklyContractible

end FilteredContractibleImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.isWeaklyContractible_of_finite_factorization,
  ``HigherToposTheory.isWeaklyContractible_of_extend_simplicialRightCone,
  ``HigherToposTheory.IsFiltered.isWeaklyContractible,
  ``HigherToposTheory.IsKappaFiltered.isWeaklyContractible]
