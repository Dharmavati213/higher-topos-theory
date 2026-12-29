module

import HigherToposTheory.Chapter2.MinimalKanFibrations

/-!
The projection from the product of the interval with the nerve of the walking
isomorphism is a Kan fibration over a nonterminal base. Its fiber over the
initial vertex has two distinct vertices joined by an actual relative cylinder.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

private abbrev base : SSet.{0} := Δ[1]

private abbrev fiber : SSet.{0} := coherentIso

private abbrev projection : base ⊗ fiber ⟶ base := fst _ _

private theorem fibration_projection : Fibration projection := by
  have h : Fibration (terminal.from fiber) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct base fiber) terminalIsTerminal).flip
    ((SSet.modelCategoryQuillen.fibration_iff _).1 h)

private abbrev selectedVertex : (Δ[0] : SSet) ⟶ base := stdSimplex.δ 1

private abbrev sectionVertex (x : fiber _⦋0⦌) : (Δ[0] : SSet) ⟶ base ⊗ fiber :=
  lift selectedVertex (SSet.const x)

example : ¬ IsMinimalInnerFibration projection := by
  let : Fibration projection := fibration_projection
  intro h
  have hKan := (isMinimalInnerFibration_iff_isMinimalKanFibration projection).1 h
  obtain ⟨H, h₀, h₁, _, _, _⟩ := isHomotopicRelOver_coherentIso.{0}
  have distinct : sectionVertex coherentIso.x₀ ≠ sectionVertex coherentIso.x₁ := by
    intro heq
    apply coherentIso_x₀_ne_x₁
    have heq' := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ snd base fiber)) heq
    simpa only [CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] using heq'
  apply distinct (hKan.2 0 _ _ ?_)
  refine ⟨lift (fst _ _ ≫ selectedVertex) H, ?_, ?_, ?_, boundary_zero_tensor_hom_ext _ _⟩
  · rw [CartesianMonoidalCategory.comp_lift, ι₀_fst_assoc, h₀]
  · rw [CartesianMonoidalCategory.comp_lift, ι₁_fst_assoc, h₁]
  · simp only [projection, CartesianMonoidalCategory.lift_fst]

end

end HigherToposTheory
