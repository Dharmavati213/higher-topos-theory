module

import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

open CategoryTheory Limits HigherToposTheory Opposite SSet Simplicial
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace LowKanTruncationExamples

private abbrev discrete (A : Type) : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj A

-- The empty Kan complex satisfies the empty alternative at degree `-1`.
example : IsHomotopyTruncated (-1) (discrete PEmpty) :=
  isHomotopyTruncated_neg_one_iff.2 (Or.inl (nonempty_isInitial_iff_isEmpty.2 ⟨PEmpty.elim⟩))

-- The point satisfies the contractible alternative.
example : IsHomotopyTruncated (-1) (Δ[0] : SSet.{0}) := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let : IsIso (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _
  exact isHomotopyTruncated_neg_one_iff.2 (Or.inr
    ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance))

-- Two distinct components are allowed at degree zero, but not at degree `-1`.
example : IsHomotopyTruncated 0 (discrete Bool) ∧ ¬ IsHomotopyTruncated (-1) (discrete Bool) := by
  refine ⟨isHomotopyTruncated_zero_const Bool, fun h ↦ ?_⟩
  have h₀ : Subsingleton (ZerothHomotopy |discrete Bool|) := by
    unfold IsHomotopyTruncated at h
    rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at h
    exact h.1 (by decide)
  let e := realizationComponentEquiv (discrete Bool)
  let label : π₀ (discrete Bool) → Bool := π₀.lift (fun x ↦ x) fun _ _ a ↦
    a.src_eq.symm.trans a.tgt_eq
  have eq := e.injective (h₀.elim (e (π₀.mk false)) (e (π₀.mk true)))
  exact Bool.false_ne_true (congrArg label eq)

end LowKanTruncationExamples
