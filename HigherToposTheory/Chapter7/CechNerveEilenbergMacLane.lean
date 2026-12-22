module

public import HigherToposTheory.Chapter7.ConnectedPointedObjects
public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
import HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# Eilenberg-MacLane objects and their loop objects (HTT Lemma 7.2.2.11(2), observation (b))

Let `g : t ⟶ x` be a pointed object of an ∞-topos with `t` final. The loop object of `x` is the
pullback `l = t ×_x t`:
```
l ⟶ t
|     | g
t ⟶ x
   g
```
In the proof of [HTT Lemma 7.2.2.11(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=745)
(printed p. 728, observation (b)), `x` is connected, so `g` is an effective epimorphism. Then
`x` is `n`-truncated (`n`-connective) if and only if `l` is `(n - 1)`-truncated
(`(n - 1)`-connective), for `n ≥ 1`. For the Čech nerve `X•` of `g`, the object `X₁` is the loop
object.

- `ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare`: a connected pointed
  object `g` is an Eilenberg-MacLane object of degree `m + 1` if and only if its loop object is
  `m`-truncated and `m`-connective. Every pullback square with sides `g`, `g` is allowed.
- `ConnectivityAmbient.exists_loopObject`: the loop square exists.
- `IsInfinityTopos.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare`: the same in an ∞-topos.

The pointed object `g` is connected exactly when `g` is an effective epimorphism
(`ConnectivityAmbient.isEffectiveEpimorphism_pointed_iff_isConnectedObject`), so the hypothesis
`hg` is the one of HTT.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Every pointed object `g : t ⟶ x` has a loop square: a pullback square with sides `g` and `g`. -/
theorem ConnectivityAmbient.exists_loopObject {C : SSet.{u}} (hC : ConnectivityAmbient C)
    {t x : C _⦋0⦌} (g : Edge t x) :
    ∃ (l : C _⦋0⦌) (f f' : Edge l t) (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare S ∧ IsSquareWithSides S f f' g g :=
  letI := hC.quasicategory
  exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration g g

/-- **HTT Lemma 7.2.2.11(2), observation (b).** Let `g : t ⟶ x` be a pointed object with `t` final
which is an effective epimorphism, that is, `x` is connected. Let `S` be a pullback square
```
l ⟶ t
|     | g
t ⟶ x
   g
```
Then `x` is `(m + 1)`-truncated if and only if the loop object `l` is `m`-truncated. -/
theorem ConnectivityAmbient.isTruncatedObject_succ_iff_of_isPullbackSquare {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x l : C _⦋0⦌} (ht : IsFinal C t) {g : Edge t x}
    (hg : IsEffectiveEpimorphism g) {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hS : IsPullbackSquare S)
    {f f' : Edge l t} (h : IsSquareWithSides S f f' g g) (m : ℕ) :
    letI := hC.quasicategory
    IsTruncatedObject ((m + 1 : ℕ) : ℤ) x ↔ IsTruncatedObject (m : ℤ) l := by
  let := hC.quasicategory
  have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  rw [hC.isTruncatedObject_iff_pointed ht hg (by positivity), hm,
    isTruncatedObject_source_iff_isTruncatedMorphism (isTruncatedObject_of_isFinal _ ht) f]
  exact isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism
    hC.hasUniversalColimitsOfShape hC.exists_isInfinityColimit hS h.left.symm h.top.symm
    h.bottom.symm h.right.symm hg (m : ℤ)

/-- **HTT Lemma 7.2.2.11(2), observation (b), connectivity.** In the situation of
`ConnectivityAmbient.isTruncatedObject_succ_iff_of_isPullbackSquare`, `x` is `(m + 1)`-connective
if and only if the loop object `l` is `m`-connective. -/
theorem ConnectivityAmbient.isNConnectiveObject_succ_iff_of_isPullbackSquare {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x l : C _⦋0⦌} (ht : IsFinal C t) {g : Edge t x}
    (hg : IsEffectiveEpimorphism g) {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hS : IsPullbackSquare S)
    {f f' : Edge l t} (h : IsSquareWithSides S f f' g g) (m : ℕ) :
    IsNConnectiveObject (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x ↔
      IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ)) l := by
  let := hC.quasicategory
  rw [hC.isNConnectiveObject_succ_iff_pointed ht hg, isNConnectiveObject_iff ht f]
  exact (hC.isNConnective_iff_of_isPullbackSquare hS h hg).symm

/-- **HTT Lemma 7.2.2.11(2), observation (b), for Eilenberg-MacLane objects.** Let `g : t ⟶ x` be a
connected pointed object (`t` final, `g` an effective epimorphism) and let `l` be its loop object,
given by any pullback square with sides `g` and `g`. Then `g` is an Eilenberg-MacLane object of
degree `m + 1` if and only if `l` is `m`-truncated and `m`-connective. -/
theorem ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x l : C _⦋0⦌} (ht : IsFinal C t) {g : Edge t x}
    (hg : IsEffectiveEpimorphism g) {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hS : IsPullbackSquare S)
    {f f' : Edge l t} (h : IsSquareWithSides S f f' g g) (m : ℕ) :
    letI := hC.quasicategory
    IsEilenbergMacLaneObject (m + 1) (arrowVertexOfEdge g) ↔
      IsTruncatedObject (m : ℤ) l ∧
        IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ)) l := by
  let := hC.quasicategory
  rw [isEilenbergMacLaneObject_arrowVertexOfEdge_iff, and_iff_right ht,
    hC.isTruncatedObject_succ_iff_of_isPullbackSquare ht hg hS h m,
    hC.isNConnectiveObject_succ_iff_of_isPullbackSquare ht hg hS h m]

/-- **HTT Lemma 7.2.2.11(2), observation (b), in an ∞-topos.** -/
theorem IsInfinityTopos.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t x l : X _⦋0⦌} (ht : IsFinal X t)
    {g : Edge t x} (hg : IsEffectiveEpimorphism g) {S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
    (hS : IsPullbackSquare S) {f f' : Edge l t} (h : IsSquareWithSides S f f' g g) (m : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    IsEilenbergMacLaneObject (m + 1) (arrowVertexOfEdge g) ↔
      IsTruncatedObject (m : ℤ) l ∧
        IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ)) l :=
  hX.connectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare ht hg hS h m

end

end HigherToposTheory
