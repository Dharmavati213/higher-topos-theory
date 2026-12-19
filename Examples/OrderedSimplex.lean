module

import HigherToposTheory.Chapter1.OrderedSimplex

open CategoryTheory Opposite HigherToposTheory

open scoped Simplicial

namespace OrderedSimplexExamples

private def vertices : Fin 3 →o ℕ where
  toFun i := 3 * i.val + 1
  monotone' := by
    intro a b h
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1

private def triangle : (orderedSimplex ℕ).obj (op ⦋2⦌) :=
  (orderedSimplexEquiv ⦋2⦌).symm vertices

-- Restrict the simplex with vertices 1, 4, 7 to the edge that omits the middle vertex.
example :
    let edge := SSet.yonedaEquiv
      (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ SSet.yonedaEquiv.symm triangle)
    orderedSimplexEquiv ⦋1⦌ edge 0 = 1 ∧ orderedSimplexEquiv ⦋1⦌ edge 1 = 7 := by
  dsimp only
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, orderedSimplexEquiv_map]
  unfold triangle
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

end OrderedSimplexExamples
