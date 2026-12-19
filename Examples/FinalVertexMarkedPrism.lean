module

import HigherToposTheory.Chapter3.FinalVertexMarkedPrism

/-! In the square prism, the final vertical edge is marked and the initial vertical edge is not. -/

open CategoryTheory MonoidalCategory HigherToposTheory SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

private abbrev squareInitialVertical : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)

example : MarkedSSet.finalVertexPrismEdge.{0} 1 ∈ (MarkedSSet.finalVertexMarkedPrism 1).marked ∧
    squareInitialVertical ∉ (MarkedSSet.finalVertexMarkedPrism 1).marked := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | ⟨x, h⟩)
  · have hx := congrArg
      (fun e : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] ↦
        (prodStdSimplex.objEquiv (SSet.yonedaEquiv e) 0).1) h
    change (0 : Fin 2) = 1 at hx
    exact Fin.zero_ne_one hx
  · have h₀ : (prodStdSimplex.objEquiv x 0).2 = 0 := congrArg
      (fun e ↦ (prodStdSimplex.objEquiv (SSet.yonedaEquiv e) 0).2) h
    have h₁ : (prodStdSimplex.objEquiv x 0).2 = 1 := congrArg
      (fun e ↦ (prodStdSimplex.objEquiv (SSet.yonedaEquiv e) 1).2) h
    exact Fin.zero_ne_one (h₀.symm.trans h₁)

end HigherToposTheory.Examples
