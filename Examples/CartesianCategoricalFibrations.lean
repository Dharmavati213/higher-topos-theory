module

import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift tensorProductIsBinaryProduct)
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

namespace CartesianCategoricalFibrationsExamples

private abbrev walk := coherentIso.{0}
private abbrev interval := (Δ[1] : SSet.{0})
private noncomputable abbrev projection : walk ⊗ interval ⟶ walk := fst _ _

private theorem projection_cartesian : IsCartesianFibration projection :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct walk interval) stdSimplex.isTerminalObj₀).flip
    (MarkedSSet.isCartesianFibration_toPoint interval)

private instance : walk.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
  (fun _ _ i hi ↦ coherentIso.rlp_terminal_from i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi))

private noncomputable def terminalIntervalVertex : (Δ[0] : SSet.{0}) ⟶ walk ⊗ interval :=
  lift (SSet.const coherentIso.x₀) (stdSimplex.δ (0 : Fin 2))

-- The walking isomorphism lifts over itself at the prescribed point of the interval fiber.
example : ∃ l : walk ⟶ walk ⊗ interval,
    coherentIso.sourceInclusion ≫ l = terminalIntervalVertex ∧ l ≫ projection = 𝟙 walk := by
  let sq : CommSq terminalIntervalVertex coherentIso.sourceInclusion projection (𝟙 walk) := ⟨by
    rw [terminalIntervalVertex, CartesianMonoidalCategory.lift_fst, Category.comp_id,
      coherentIso.sourceInclusion_eq_const]⟩
  obtain ⟨l⟩ := (((quasicategoryIsofibrations_iff projection).1
    projection_cartesian.quasicategoryIsofibrations).2.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

-- Recover a Cartesian lift of the forward edge with prescribed target in the other endpoint fiber.
example : ∃ e : (Δ[1] : SSet.{0}) ⟶ walk ⊗ interval,
    stdSimplex.δ (0 : Fin 2) ≫ e = lift (SSet.const coherentIso.x₁) (stdSimplex.δ (0 : Fin 2)) ∧
    e ≫ projection = SSet.yonedaEquiv.symm coherentIso.hom.edge ∧ IsCartesianEdge projection e := by
  have hCat := projection_cartesian.categoricalFibrations
  have hCart := isCartesianFibration_iff_categoricalFibrations_of_kanComplex.2 hCat
  apply hCart.2
  rw [CartesianMonoidalCategory.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]

/-- The projection with interval fiber is a categorical fibration over the middle horn. -/
example : ¬ (Λ[2, 1] : SSet.{0}).Quasicategory ∧
    categoricalFibrations (fst (Λ[2, 1] : SSet.{0}) interval) := by
  have hp : IsCartesianFibration (fst (Λ[2, 1] : SSet.{0}) interval) :=
    isCartesianFibration_of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (tensorProductIsBinaryProduct (Λ[2, 1] : SSet.{0}) interval) stdSimplex.isTerminalObj₀).flip
      (MarkedSSet.isCartesianFibration_toPoint interval)
  exact ⟨not_quasicategory_horn_two_one, hp.categoricalFibrations_of_arbitrary_base⟩

end CartesianCategoricalFibrationsExamples
