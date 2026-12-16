module

public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter4.InitialObjectDuality

/-!
# Right exact functors preserve initial objects

[HTT Lemma 5.3.2.7, printed p. 392](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=410)
(April 9, 2017): a right exact functor between ∞-categories carries an initial object to an
initial object. Here "initial" is the dual of Definition 1.2.12.1 (Remark 1.2.12.6): initial in
the H-enriched homotopy category (`SimplicialMap.IsHInitial`).

`HigherToposTheory.Chapter5.RightExact` proves the lemma for strongly initial vertices, the dual
of Definition 1.2.12.3 (`IsKappaRightExact.isInitial_image`), at every regular cardinal `κ`. A
`κ`-right exact functor is by definition a functor between quasicategories, and in a
quasicategory an H-initial vertex is strongly initial and conversely, by the dual of
Corollary 1.2.12.5 (`SimplicialMap.isHInitial_iff_isInitial`). That corollary rests on
Proposition 2.2.4.1 and comes from `HigherToposTheory.Chapter4.InitialObjectDuality`. This module
is a leaf, so `RightExact` does not import that proof. Right exactness is the case `κ = ℵ₀`
(`IsRightExact`). The set-theoretic scope of `κ` and of the test right fibrations is that of
`RightExact`.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- **HTT Lemma 5.3.2.7.** A `κ`-right exact functor `F : A ⟶ B` carries an initial object of `A`
in the sense of the dual of Definition 1.2.12.1 to an initial object of `B` in that sense. For
`κ = ℵ₀` this is the printed statement for right exact functors. Both `A` and `B` are
quasicategories, so the dual of Corollary 1.2.12.5 reduces the claim to
`IsKappaRightExact.isInitial_image`. -/
theorem IsKappaRightExact.isHInitial_image {A B : SSet.{u}} {κ : Cardinal.{v}} {F : A ⟶ B}
    (hF : IsKappaRightExact F κ) {x : A _⦋0⦌} (hx : SimplicialMap.IsHInitial x) :
    SimplicialMap.IsHInitial (F.app (op ⦋0⦌) x) := by
  have : A.Quasicategory := hF.1
  have : B.Quasicategory := hF.2.1
  rw [SimplicialMap.isHInitial_iff_isInitial] at hx ⊢
  exact hF.isInitial_image hx

end HigherToposTheory
