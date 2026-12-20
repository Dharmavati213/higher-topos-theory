module

import HigherToposTheory.Chapter5.FactorizationSystems
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Order.Fin.Basic

/-!
Concrete examples and negative controls for HTT §5.2.8 (`FactorizationSystems.lean`):

1. In the nerve of the walking arrow `Fin 2`, the non-identity arrow `f : 0 ⟶ 1` is NOT left
   orthogonal to itself (negative control via Remark 5.2.8.5 `hasLiftingProperty_of_isOrthogonal_nerve`),
   while the identity arrow `𝟙 0` IS left orthogonal to `f` (Proposition 5.2.8.6 (1)).
2. The trivial factorization system `(SL, SR)` on `nerve (Fin 2)` (Example 5.2.8.9) has `f ∉ SL`
   (negative control) and `f ∈ SR`, and its left subcategory `C_L` contains `𝟙 0` but not `f`
   (Remark 5.2.8.14).
3. The identity coCartesian fibration `p = 𝟙 (nerve (Fin 2))` produces the opposite factorization
   system `(Set.univ, Set.ofPred IsEquivalenceEdge)` via Example 5.2.8.15.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

private abbrev Arrow := Fin 2

private def nonIso : (0 : Arrow) ⟶ 1 := homOfLE (by decide)

private theorem not_hasLiftingProperty_nonIso_self : ¬ HasLiftingProperty nonIso nonIso := by
  intro h
  have sq : CommSq (𝟙 (0 : Arrow)) nonIso nonIso (𝟙 (1 : Arrow)) := ⟨by simp⟩
  obtain ⟨⟨l⟩⟩ := h.sq_hasLift sq
  exact absurd (leOfHom l.l) (by decide)

/-- Negative control: in `nerve (Fin 2)`, the non-isomorphism `0 ⟶ 1` is not orthogonal to itself. -/
example : ¬ IsOrthogonal (nerveEdge nonIso) (nerveEdge nonIso) := fun h ↦
  not_hasLiftingProperty_nonIso_self (hasLiftingProperty_of_isOrthogonal_nerve h)

/-- Positive witness: in `nerve (Fin 2)`, the identity `𝟙 0` is left orthogonal to `0 ⟶ 1`. -/
example : IsOrthogonal (nerveEdge (𝟙 (0 : Arrow))) (nerveEdge nonIso) := by
  apply isOrthogonal_of_isEquivalenceEdge_left
  change IsIso (SSet.HomotopyCategory.homMk
    (SSet.Edge.mk' (SSet.yonedaEquiv (nerveEdge (𝟙 (0 : Arrow))))))
  let v0 : (nerve Arrow) _⦋0⦌ := ComposableArrows.mk₀ (0 : Arrow)
  have hYon : SSet.yonedaEquiv (nerveEdge (𝟙 (0 : Arrow))) =
      (ComposableArrows.mk₁ (𝟙 (0 : Arrow)) : (nerve Arrow) _⦋1⦌) :=
    Equiv.apply_symm_apply _ _
  have hEdge : (SSet.Edge.mk' (SSet.yonedaEquiv (nerveEdge (𝟙 (0 : Arrow))))).edge =
      (SSet.Edge.id v0).edge := by
    rw [SSet.Edge.mk'_edge, hYon]
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have hSrc : (nerve Arrow).δ (1 : Fin 2) (SSet.yonedaEquiv (nerveEdge (𝟙 (0 : Arrow)))) = v0 := by
    rw [hYon]; exact ComposableArrows.ext₀ rfl
  have hTgt : (nerve Arrow).δ (0 : Fin 2) (SSet.yonedaEquiv (nerveEdge (𝟙 (0 : Arrow)))) = v0 := by
    rw [hYon]; exact ComposableArrows.ext₀ rfl
  have hGen : ∀ {x y : (nerve Arrow) _⦋0⦌} (e : (nerve Arrow).Edge x y)
      (hx : x = v0) (hy : y = v0), e.edge = (SSet.Edge.id v0).edge →
      IsIso (SSet.HomotopyCategory.homMk e) := by
    rintro _ _ e rfl rfl he
    rw [show e = SSet.Edge.id v0 from SSet.Edge.ext he, SSet.HomotopyCategory.homMk_id]
    infer_instance
  exact hGen (SSet.Edge.mk' (SSet.yonedaEquiv (nerveEdge (𝟙 (0 : Arrow))))) hSrc hTgt hEdge

/-- Positive and negative witness for the trivial factorization system (Example 5.2.8.9) and its
left/right subcategories (Remark 5.2.8.14) on `nerve (Fin 2)`. -/
example :
    let h := trivialFactorizationSystem (nerve Arrow)
    SSet.yonedaEquiv (nerveEdge nonIso) ∉ h.leftSubcategory.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv (nerveEdge nonIso) ∈ h.rightSubcategory.obj (op ⦋1⦌) := by
  intro h
  refine ⟨?_, ?_⟩
  · rw [h.mem_leftSubcategory_edge_iff]
    intro heq
    exact not_hasLiftingProperty_nonIso_self
      (hasLiftingProperty_of_isOrthogonal_nerve (isOrthogonal_of_isEquivalenceEdge_left heq))
  · rw [h.mem_rightSubcategory_edge_iff]
    exact Set.mem_univ _

/-- Example 5.2.8.15 specialization for `p = 𝟙 (nerve (Fin 2))`: recovers the opposite of
Example 5.2.8.9, where every morphism lies in `SL` and `nonIso ∉ SR`. -/
example :
    let p : nerve Arrow ⟶ nerve Arrow := 𝟙 (nerve Arrow)
    nerveEdge nonIso ∈ Set.ofPred (IsCocartesianEdge p) ∧
    nerveEdge nonIso ∉ (Set.ofPred fun g : (Δ[1] : SSet.{0}) ⟶ nerve Arrow ↦ IsEquivalenceEdge (g ≫ p)) ∧
    IsFactorizationSystem (Set.univ : Set ((Δ[1] : SSet.{0}) ⟶ nerve Arrow))
      (Set.ofPred (IsEquivalenceEdge (C := nerve Arrow))) := by
  intro p
  have hp : IsCocartesianFibration p := by
    change IsCartesianFibration (SSet.opFunctor.map (𝟙 (nerve Arrow)))
    rw [SSet.opFunctor.map_id]
    exact isCartesianFibration_of_isIso (𝟙 _)
  have h := hp.factorizationSystem
  refine ⟨?_, ?_, ?_⟩
  · rw [IsCocartesianFibration.left_eq_univ_of_isIso]
    exact Set.mem_univ _
  · rw [IsCocartesianFibration.right_eq_equivalences_of_isIso]
    intro heq
    exact not_hasLiftingProperty_nonIso_self
      (hasLiftingProperty_of_isOrthogonal_nerve (isOrthogonal_of_isEquivalenceEdge_left heq))
  · rw [IsCocartesianFibration.left_eq_univ_of_isIso (p := p),
      IsCocartesianFibration.right_eq_equivalences_of_isIso (p := p)] at h
    exact h

end HigherToposTheory.Examples
