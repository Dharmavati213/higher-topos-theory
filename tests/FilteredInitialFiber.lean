import HigherToposTheory.Chapter5.FilteredInitialFiber

/-! For a `1`-universe simplicial set and `0`-universe filter cardinal, the
same initial fiber satisfies the conclusion of the source proof and refutes
the printed Kan condition. -/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

example : ∃ (E B : SSet.{1}) (p : E ⟶ B) (b : B _⦋0⦌),
    B.Quasicategory ∧ IsCartesianFibration p ∧ IsKappaFiltered E Cardinal.aleph0.{0} ∧
      SimplicialMap.IsHInitial b ∧
      (IsWeaklyContractible (pullback p (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B)) ∧
        ¬ (pullback p (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B)).KanComplex) := by
  obtain ⟨(E : SSet.{1}), B, p, b, hB, hp, hE, hb, hNotKan⟩ :=
    exists_isKappaFiltered_isCartesianFibration_initialFiber_not_kanComplex Cardinal.isRegular_aleph0.{0}
  let : B.Quasicategory := hB
  exact ⟨E, B, p, b, hB, hp, hE, hb,
    isWeaklyContractible_initialFiber_of_isCartesianFibration p hp hE b hb, hNotKan⟩
