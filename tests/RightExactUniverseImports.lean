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

end HigherToposTheory
