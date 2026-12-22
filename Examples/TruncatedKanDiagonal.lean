module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter5.TruncatedKanDiagonal

/-!
Non-vacuous examples exercising HTT Lemma 5.5.6.17
(`HigherToposTheory.Chapter5.TruncatedKanDiagonal`):
1. The standard point `Δ[0]` is `(-2)`-truncated, so `functorDiagonal ∂Δ[0] Δ[0]`
   admits a simplicial homotopy inverse.
2. The discrete two-point Kan complex `discrete Bool` is `0`-truncated (so
   `functorDiagonal ∂Δ[2] (discrete Bool)` admits a simplicial homotopy inverse)
   and is not `(-1)`-truncated (so `functorDiagonal ∂Δ[1] (discrete Bool)` has
   no simplicial homotopy inverse).
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet Simplicial
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncatedKanDiagonal

private abbrev discrete (A : Type) : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj A

/-- `Δ[0]` is `(-2)`-truncated, so its diagonal into `Δ[0]^{∂Δ^0}` is a simplicial
homotopy equivalence. -/
example : HasSimplicialHomotopyInverse (functorDiagonal (∂Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  have htr : IsHomotopyTruncated (-2) (Δ[0] : SSet.{0}) := by
    let : IsIso (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _
    exact isHomotopyTruncated_neg_two_iff.2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance)
  exact (isHomotopyTruncated_iff_hasSimplicialHomotopyInverse_functorDiagonal_boundary
    (X := (Δ[0] : SSet.{0})) (k := -2) (le_refl (-2))).1 htr

/-- The discrete two-point Kan complex has a homotopy-equivalent diagonal for `∂Δ^2`
(being `0`-truncated), but fails the diagonal equivalence for `∂Δ^1` (not being
`(-1)`-truncated). -/
example :
    HasSimplicialHomotopyInverse (functorDiagonal (∂Δ[2] : SSet.{0}) (discrete Bool)) ∧
      ¬ HasSimplicialHomotopyInverse (functorDiagonal (∂Δ[1] : SSet.{0}) (discrete Bool)) := by
  have h0 : IsHomotopyTruncated 0 (discrete Bool) := isHomotopyTruncated_zero_const Bool
  have hnot : ¬ IsHomotopyTruncated (-1) (discrete Bool) := by
    intro h
    have hsub : Subsingleton (ZerothHomotopy |discrete Bool|) := by
      unfold IsHomotopyTruncated at h
      rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at h
      exact h.1 (by decide)
    let e := realizationComponentEquiv (discrete Bool)
    let label : π₀ (discrete Bool) → Bool := π₀.lift (fun x ↦ x) fun _ _ a ↦
      a.src_eq.symm.trans a.tgt_eq
    have eq := e.injective (hsub.elim (e (π₀.mk false)) (e (π₀.mk true)))
    exact Bool.false_ne_true (congrArg label eq)
  refine ⟨?_, ?_⟩
  · exact (isHomotopyTruncated_iff_hasSimplicialHomotopyInverse_functorDiagonal_boundary
      (X := discrete Bool) (k := 0) (by decide)).1 h0
  · intro heq
    exact hnot ((isHomotopyTruncated_iff_hasSimplicialHomotopyInverse_functorDiagonal_boundary
      (X := discrete Bool) (k := -1) (by decide)).2 heq)

end HigherToposTheory.Examples.TruncatedKanDiagonal
