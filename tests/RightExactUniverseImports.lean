module

import HigherToposTheory.Chapter5.RightExactUniverse

open CategoryTheory Limits
open scoped Simplicial

namespace HigherToposTheory

example {A B : SSet.{0}} (f : A ⟶ B) {κ : Cardinal.{2}} (hf : IsKappaRightExact f κ)
    {E : SSet.{1}} (p : E ⟶ (SSet.uliftFunctor.{1, 0}).obj B)
    (hp : IsRightFibration p) (hE : IsKappaFiltered E κ) :
    IsKappaFiltered (pullback ((SSet.uliftFunctor.{1, 0}).map f) p) κ :=
  ((isKappaRightExact_ulift_iff f κ).2 hf).2.2.2 p hp hE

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

#print axioms isKappaRightExact_ulift_iff

end HigherToposTheory
