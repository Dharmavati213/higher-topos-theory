module

import HigherToposTheory.Chapter5.RightExactUniverse

open CategoryTheory Limits
open scoped Simplicial

namespace HigherToposTheory

example :
    IsKappaRightExact
      ((SSet.uliftFunctor.{1, 0}).map (prod.fst : (Δ[1] : SSet.{0}) ⨯ Δ[1] ⟶ Δ[1]))
      Cardinal.aleph0.{2} := by
  have h : LeanFormalizations.Quasicategories.IsKappaFiltered (Δ[1] : SSet.{0})
      Cardinal.aleph0.{2} :=
    LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0
  let : (Δ[1] : SSet.{0}).Quasicategory := h.quasicategory
  apply (isKappaRightExact_ulift_iff _ _).2
  exact (isKappaRightExact_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaRightExact_prodFst h)

end HigherToposTheory
