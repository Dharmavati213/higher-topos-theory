module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter4.InitialObjectDuality
import LeanFormalizations.Quasicategories.FilteredCartesianFibrationInitialFiber
import LeanFormalizations.Quasicategories.FilteredRightFibrationInitialFiber

/-!
# The initial fiber of a filtered Cartesian fibration

[HTT Lemma 5.3.2.6, printed p. 392](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=410)
proves weak contractibility of the fiber over an initial vertex. The Kan condition in
its printed statement fails for general Cartesian fibrations, as witnessed by the
walking arrow over a point. For right fibrations, as in Lemma 5.3.2.7, the fiber
is also Kan.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- The actual fiber over a Book initial vertex of a Cartesian fibration with
`κ`-filtered total space is `κ`-filtered. -/
theorem isKappaFiltered_initialFiber_of_isCartesianFibration
    {E B : SSet.{u}} [B.Quasicategory] {κ : Cardinal.{v}} (p : E ⟶ B)
    (hp : IsCartesianFibration p) (hE : IsKappaFiltered E κ) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    IsKappaFiltered (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) κ :=
  (isKappaFiltered_iff_shared _ κ).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_initialFiber_of_cartesianFibrations
      p ((isCartesianFibration_iff_shared p).1 hp) ((isKappaFiltered_iff_shared E κ).1 hE)
      b ((SimplicialMap.isHInitial_iff_isInitial b).1 hb))

/-- The weak contractibility conclusion of the proof of HTT Lemma 5.3.2.6,
with a `κ`-filtered total space for any regular `κ`. -/
theorem isWeaklyContractible_initialFiber_of_isCartesianFibration
    {E B : SSet.{u}} [B.Quasicategory] {κ : Cardinal.{v}} (p : E ⟶ B)
    (hp : IsCartesianFibration p) (hE : IsKappaFiltered E κ) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    IsWeaklyContractible (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) :=
  (isKappaFiltered_initialFiber_of_isCartesianFibration p hp hE b hb).isWeaklyContractible

/-- The initial fiber of a right fibration with `κ`-filtered total space is a
weakly contractible Kan complex, the specialization used in HTT Lemma 5.3.2.7. -/
theorem kanComplex_and_isWeaklyContractible_initialFiber_of_isRightFibration
    {E B : SSet.{u}} [B.Quasicategory] {κ : Cardinal.{v}} (p : E ⟶ B)
    (hp : IsRightFibration p) (hE : IsKappaFiltered E κ) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex ∧
      IsWeaklyContractible (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) := by
  let F := pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  have hKan : F.KanComplex :=
    ((isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber p).1 hp).2 b
  refine ⟨hKan, (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations F).2 ?_⟩
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_initialFiber_of_isKappaFiltered
    p ((isRightFibration_iff_rightFibrations p).1 hp) ((isKappaFiltered_iff_shared E κ).1 hE)
    b ((SimplicialMap.isHInitial_iff_isInitial b).1 hb)

/-- A filtered Cartesian fibration can have a non-Kan fiber over a Book
initial object. The shared witness is the walking arrow over the point. -/
theorem exists_isKappaFiltered_isCartesianFibration_initialFiber_not_kanComplex
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ∃ (E B : SSet.{u}) (p : E ⟶ B) (b : B _⦋0⦌),
      B.Quasicategory ∧ IsCartesianFibration p ∧ IsKappaFiltered E κ ∧ SimplicialMap.IsHInitial b ∧
        ¬ (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex := by
  obtain ⟨(E : SSet.{u}), B, p, b, hB, hp, hE, hb, hNotKan⟩ :=
    LeanFormalizations.Quasicategories.exists_filtered_cartesianFibration_initialFiber_not_kanComplex hκ
  let : B.Quasicategory := hB
  exact ⟨E, B, p, b, hB, (isCartesianFibration_iff_shared p).2 hp,
    (isKappaFiltered_iff_shared E κ).2 hE, (SimplicialMap.isHInitial_iff_isInitial b).2 hb, hNotKan⟩

end HigherToposTheory
