import HigherToposTheory.Chapter1.FreeEndomorphismPresentation

/-! The finite presentation contains the generator. Its target contains the
square as a distinct arrow and has an infinite discrete right mapping space. -/

open CategoryTheory HigherToposTheory HigherToposTheory.FreeEndomorphism Opposite
open scoped Simplicial

example : Nerve.Quasicategory := inferInstance

example : ComposableArrows.mk₁ (power 1) ∈ presentation.obj (op ⦋1⦌) ∧
    ComposableArrows.mk₁ (power 1) ∈ Nerve.nonDegenerate 1 :=
  ⟨generator_mem, generator_nondegenerate⟩

example : ComposableArrows.mk₁ (power 1 ≫ power 1) ∉ presentation.obj (op ⦋1⦌) := by
  rw [power_comp]
  exact generator_square_notMem

example : power 1 ≫ power 1 ≠ power 1 := by
  intro h
  have hh := congrArg lengthEquiv (Eq.trans (power_comp 1 1).symm h)
  exact (show (2 : ℕ) ≠ 1 by decide) hh

example : Infinite ((rightMappingSpace vertex vertex) _⦋0⦌) := by
  let e : ((rightMappingSpace vertex vertex) _⦋0⦌) ≃ ℕ :=
    (rightMappingSpaceIsoNat.app (op ⦋0⦌)).toEquiv
  exact Infinite.of_injective e.symm e.symm.injective
