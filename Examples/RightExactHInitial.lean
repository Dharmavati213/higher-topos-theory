import HigherToposTheory.Chapter5.RightExactHInitial

/-!
Examples for HTT Lemma 5.3.2.7 in its printed form, for initial objects in the
sense of the dual of Definition 1.2.12.1 (`HigherToposTheory.Chapter5.RightExactHInitial`). Run
with `lake env lean -DwarningAsError=true Examples/RightExactHInitial.lean` after building the Book.

* **The printed case.** A right exact functor, the case `κ = ℵ₀`, carries initial objects to
  initial objects.
* **A concrete instance.** The identity of `Δ[1]` is right exact, and vertex 0 is initial in
  that sense, so its image is.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace RightExactHInitialTests

-- HTT Lemma 5.3.2.7 for right exact functors.
example {A B : SSet.{u}} {F : A ⟶ B} (hF : IsRightExact F) {x : A _⦋0⦌}
    (hx : SimplicialMap.IsHInitial x) : SimplicialMap.IsHInitial (F.app (op ⦋0⦌) x) :=
  hF.isHInitial_image hx

-- The same for every regular cardinal.
example {A B : SSet.{u}} {κ : Cardinal.{v}} {F : A ⟶ B} (hF : IsKappaRightExact F κ)
    {x : A _⦋0⦌} (hx : SimplicialMap.IsHInitial x) :
    SimplicialMap.IsHInitial (F.app (op ⦋0⦌) x) :=
  hF.isHInitial_image hx

-- The identity of `Δ[1]` is right exact and carries the initial vertex 0 to itself.
example : SimplicialMap.IsHInitial (NatTrans.app (𝟙 (Δ[1] : SSet.{u})) (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.{u}.symm 0)) :=
  (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0.{u} (𝟙 (Δ[1] : SSet.{u})))
    |>.isHInitial_image isHInitial_stdSimplex_zero

end RightExactHInitialTests
