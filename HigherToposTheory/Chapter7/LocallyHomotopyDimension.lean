module

public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter7.HomotopyDimension

import HigherToposTheory.Chapter6.ConnectivityInvariance

/-!
# ∞-topoi locally of homotopy dimension at most `n`

[HTT Definition 7.2.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, PDF p. 738, printed p. 720). An ∞-topos is locally of homotopy dimension at most
`n` if it is generated under colimits by objects `U` whose slices have homotopy dimension at most
`n`.

## Main results

- `IsLocallyOfHomotopyDimensionLE`: HTT Definition 7.2.1.8.
- `hasHomotopyDimensionLE_iff_of_isFinal`: the choice of the final object does not matter.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- **HTT Definition 7.2.1.8.** `C` is locally of homotopy dimension at most `n` if there is a
small family of objects `U i` which generates `C` under small colimits, such that each slice
`C_{/U i}` has homotopy dimension at most `n`.

*Generation* is meant as in HTT Definition 5.1.5.7: every full subcategory which contains all the
`U i` and is stable under small colimits is all of `C`. Small means small in the universe `u`,
while `C` lies in the universe `v`, so `v = u + 1` for an ∞-topos such as `P(S)` or `Shv(X)`. The
source speaks of a collection of objects and does not mention its size. For a presentable `C` a
large generating collection has a small generating subcollection: each object is obtained from a
small part of it, and a small set of objects generates `C`. This remark is not proved here.

The homotopy dimension of the slice is tested at its final object `id : U i ⟶ U i`. Any other
final object gives the same condition, by `hasHomotopyDimensionLE_iff_of_isFinal`. As in
`HasHomotopyDimensionLE`, the bound `n` is `⊥`, which stands for `−1`, or a natural number. -/
@[expose] def IsLocallyOfHomotopyDimensionLE (C : SSet.{v}) (n : WithBot ℕ) : Prop :=
  ∃ (ι : Type u) (U : ι → C _⦋0⦌), GeneratesUnderSmallColimits.{u} (Set.range U) ∧
    ∀ i, HasHomotopyDimensionLE
      (simplicialOvercategory (SSet.const (U i) : (Δ[0] : SSet.{v}) ⟶ C))
      (overcategoryVertex (Edge.id (U i))) n

/-- The condition on the homotopy dimension does not depend on the choice of the final object. -/
theorem hasHomotopyDimensionLE_iff_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t t' : C _⦋0⦌}
    (ht : IsFinal C t) (ht' : IsFinal C t') (n : WithBot ℕ) :
    HasHomotopyDimensionLE C t n ↔ HasHomotopyDimensionLE C t' n := by
  have key {t t' : C _⦋0⦌} (ht : IsFinal C t) (ht' : IsFinal C t')
      (h : HasHomotopyDimensionLE C t n) : HasHomotopyDimensionLE C t' n := by
    intro x f hf
    obtain ⟨g, h₁, h₀⟩ := ht.exists_hom x
    obtain ⟨k, h₁', h₀'⟩ := ht.exists_hom t'
    obtain ⟨s⟩ := h x (Edge.mk g h₁ h₀)
      ((isNConnective_iff_of_isFinal ht' ht (Iso.refl _) f (Edge.mk g h₁ h₀) _).1 hf)
    exact ⟨(Edge.mk k h₁' h₀').comp s⟩
  exact ⟨key ht ht', key ht' ht⟩

end HigherToposTheory
