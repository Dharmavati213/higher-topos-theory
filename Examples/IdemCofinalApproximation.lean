module

import HigherToposTheory.Chapter4.IdemCofinalApproximation
import HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
# Examples and negative controls for HTT Proposition 4.4.5.17 and Remark 4.4.5.18

* Positive witnesses:
  1. `ULift ℕ` (`natToIdemMap`) is cofinal and yields an equivalence of undercategories and
     preservation/reflection of initial cocones for `idemToIdemPlus : Idem ⟶ IdemPlus`.
  2. `ULift ℤ` (which has neither a smallest nor a largest element) also gives a cofinal map
     `N(ULift ℤ) ⟶ Idem`.
  3. Concrete evaluation of `natToIdemMap ≫ idemToIdemPlus` on vertices and strict edges `0 < 1`.
* Negative controls:
  1. Finite linear order with a largest element (`Fin 1`): `linearOrderToIdemMap (Fin 1)` is NOT
     cofinal, because the comma poset `Fin 1 × Bool` is discrete with two elements and hence has
     two path components.
  2. Empty linear order (`PEmpty`): `linearOrderToIdemMap PEmpty` is NOT cofinal, because the comma
     poset `PEmpty × Bool` is empty and hence has no path components.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace IdemCofinalApproximationExamples

/-! ### Positive witnesses -/

/-- HTT Remark 4.4.5.18: `N(ULift ℕ) ⟶ Idem` is cofinal. -/
example : IsCofinal natToIdemMap.{u} :=
  isCofinal_natToIdemMap.{u}

/-- HTT Proposition 4.4.5.17 applied to `ULift ℤ` (no largest element and no smallest element). -/
example : IsCofinal (linearOrderToIdemMap (ULift.{u} ℤ)) := by
  let : NoMaxOrder (ULift.{u} ℤ) := ⟨fun z ↦ ⟨ULift.up (z.down + 1), lt_add_one z.down⟩⟩
  exact isCofinal_linearOrderToIdemMap (ULift.{u} ℤ)

/-- Uniqueness of the nondegenerate-preserving map `N(ULift ℕ) ⟶ Idem`. -/
example : ∃! p : nerve (ULift.{u} ℕ) ⟶ (LeanFormalizations.Quasicategories.Idem : SSet.{u}),
    ∀ (n : ℕ) (s : (nerve (ULift.{u} ℕ)) _⦋n⦌),
      s ∈ (nerve (ULift.{u} ℕ)).nonDegenerate n →
        p.app (op ⦋n⦌) s ∈ LeanFormalizations.Quasicategories.Idem.nonDegenerate n :=
  existsUnique_nonDegenerate_to_idem (ULift.{u} ℕ)

/-- Concrete evaluation on `idemToIdemPlus : Idem ⟶ IdemPlus`: every vertex goes to `X` and the
edge `0 < 1` goes to the idempotent `e`. -/
example :
    (natToIdemMap.{u} ≫ idemToIdemPlus.{u}).app (op ⦋0⦌) (nerveVertex (ULift.up (0 : ℕ))) =
      idemToIdemPlus.{u}.app (op ⦋0⦌) (idemChainE 0) ∧
    (natToIdemMap.{u} ≫ idemToIdemPlus.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfLE (le_of_lt (show ULift.up (0 : ℕ) < ULift.up 1 by
          exact Nat.zero_lt_one)))) =
      idemToIdemPlus.{u}.app (op ⦋1⦌) (idemChainE 1) :=
  ⟨natToIdemMap_comp_app_zero idemToIdemPlus.{u} (ULift.up 0),
   natToIdemMap_comp_app_edge idemToIdemPlus.{u} (show ULift.up (0 : ℕ) < ULift.up 1 from
     Nat.zero_lt_one)⟩

/-- HTT Remark 4.4.5.18 on `idemToIdemPlus : Idem ⟶ IdemPlus`: restriction along `natToIdemMap`
induces a categorical equivalence of undercategories and preserves/reflects Book colimit cocones. -/
example (c : (simplicialUndercategory idemToIdemPlus.{u}) _⦋0⦌) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := natToIdemMap.{u} ≫ idemToIdemPlus.{u})
        idemToIdemPlus.{u} natToIdemMap.{u} (𝟙 IdemPlus) (by simp)) ∧
    (SimplicialMap.IsHInitial c ↔
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryChange (r := natToIdemMap.{u} ≫ idemToIdemPlus.{u})
          idemToIdemPlus.{u} natToIdemMap.{u} (𝟙 IdemPlus) (by simp)).app _ c)) :=
  ⟨isCategoricalEquivalence_simplicialUndercategoryRestrict_natToIdemMap idemToIdemPlus.{u},
   isHInitial_simplicialUndercategoryRestrict_natToIdemMap_iff idemToIdemPlus.{u} c⟩

/-! ### Negative control 1: finite linear order with a largest element (`Fin 1`) -/

private def fin1Flag (x : (nerve (LinearOrderIdemCommaPoset (Fin 1))) _⦋0⦌) : Bool :=
  (nerveEquiv x).snd

private theorem fin1Flag_eq_of_edge
    {x y : (nerve (LinearOrderIdemCommaPoset (Fin 1))) _⦋0⦌}
    (e : (nerve (LinearOrderIdemCommaPoset (Fin 1))).Edge x y) :
    fin1Flag x = fin1Flag y := by
  have hle : nerveEquiv x ≤ nerveEquiv y := leOfHom (nerve.homEquiv e)
  rw [LinearOrderIdemCommaPoset.le_iff] at hle
  rcases hle with h | ⟨-, hlt⟩
  · exact congrArg LinearOrderIdemCommaPoset.snd h
  · exact (lt_irrefl (0 : Fin 1) (by
      have hx : (nerveEquiv x).fst = 0 := Subsingleton.elim _ _
      have hy : (nerveEquiv y).fst = 0 := Subsingleton.elim _ _
      rwa [hx, hy] at hlt)).elim

/-- Negative control for HTT Proposition 4.4.5.17: the "no largest element" hypothesis is
necessary. For `A = Fin 1`, the comma poset `A' = Fin 1 × Bool` is discrete with two elements, so
its nerve has two path components and `linearOrderToIdemMap (Fin 1)` is not cofinal. -/
theorem not_isCofinal_linearOrderToIdemMap_fin1 :
    ¬ IsCofinal (linearOrderToIdemMap (Fin 1)) := by
  intro hcof
  rw [isCofinal_iff_isWeaklyContractible_pullback] at hcof
  have hwc : IsWeaklyContractible (nerve (LinearOrderIdemCommaPoset (Fin 1))) :=
    (isWeaklyContractible_iff_of_iso
      (asIso (linearOrderIdemCommaComparison (Fin 1)))).2 (hcof idemVertex)
  have hb := (isIso_iff_bijective _).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ hwc)
  let a : (nerve (LinearOrderIdemCommaPoset (Fin 1))) _⦋0⦌ :=
    nerveEquiv.symm ⟨0, false⟩
  let b : (nerve (LinearOrderIdemCommaPoset (Fin 1))) _⦋0⦌ :=
    nerveEquiv.symm ⟨0, true⟩
  have hab : π₀.mk a = π₀.mk b := hb.1 (by
    change mapπ₀ _ (π₀.mk a) = mapπ₀ _ (π₀.mk b)
    rw [mapπ₀_mk, mapπ₀_mk]
    exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  have h := congrArg (π₀.lift fin1Flag fun _ _ e ↦ fin1Flag_eq_of_edge e) hab
  rw [π₀.lift_mk, π₀.lift_mk] at h
  simp [a, b, fin1Flag] at h

/-! ### Negative control 2: empty linear order (`PEmpty`) -/

/-- Negative control for HTT Proposition 4.4.5.17: the nonemptiness hypothesis is necessary. For
`A = PEmpty`, the comma poset `A'` is empty, so its nerve has no vertices and
`linearOrderToIdemMap PEmpty` is not cofinal. -/
theorem not_isCofinal_linearOrderToIdemMap_pempty :
    ¬ IsCofinal (linearOrderToIdemMap PEmpty.{u + 1}) := by
  intro hcof
  rw [isCofinal_iff_isWeaklyContractible_pullback] at hcof
  have hwc : IsWeaklyContractible (nerve (LinearOrderIdemCommaPoset PEmpty.{u + 1})) :=
    (isWeaklyContractible_iff_of_iso
      (asIso (linearOrderIdemCommaComparison PEmpty.{u + 1}))).2 (hcof idemVertex)
  have hb := (isIso_iff_bijective _).1
    (simplicialGeometricWeakEquivalences_invertedBy_components _ hwc)
  obtain ⟨a, -⟩ := hb.2 (π₀.mk (stdSimplex.obj₀Equiv.symm 0))
  induction a using π₀.rec with
  | mk x => exact (nerveEquiv x).fst.elim

end IdemCofinalApproximationExamples
