module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.RelativeJoyalLiftTransfer
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open scoped Simplicial

namespace RelativeJoyalLiftTransferExamples

noncomputable section

private abbrev Interval := (Δ[1] : SSet.{1})
private abbrev Boundary := (∂Δ[1] : SSet.{1})
private abbrev J := SSet.coherentIso.{1}
private abbrev Total := Interval ⊗ Interval

private abbrev j : Boundary ⟶ Interval := (SSet.boundary 1).ι
private abbrev i : Boundary ⊗ J ⟶ Interval ⊗ J := j ▷ J
private abbrev a : Boundary ⊗ J ⟶ Boundary := fst _ _
private abbrev b : Interval ⊗ J ⟶ Interval := fst _ _
private abbrev p : Total ⟶ Interval := fst _ _
private abbrev label : Total ⟶ Interval := snd _ _

private abbrev comparison : CommSq i a b j := ⟨CartesianMonoidalCategory.whiskerRight_fst j J⟩

private theorem p_fibration : categoricalFibrations p := by
  have h := (quasicategory_iff_categoricalFibrations_terminal_from Interval).1 inferInstance
  exact categoricalFibrations.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct Interval Interval)
      terminalIsTerminal).flip h

private abbrev diagonal : Interval ⟶ Total := lift (𝟙 Interval) (𝟙 Interval)
private abbrev prescribed : Boundary ⟶ Total := j ≫ diagonal

private theorem sq : CommSq prescribed j p (𝟙 Interval) := ⟨by
  rw [Category.assoc, CartesianMonoidalCategory.lift_fst]⟩

-- The comparison collapses the coherent interval in both boundary and bulk.
-- The base remains the walking arrow, and the two prescribed fiber labels
-- 0 and 1 must survive the descent of the lift.
example : ∃ F : Interval ⟶ Total,
    j ≫ F = prescribed ∧ F ≫ p = 𝟙 Interval ∧ j ≫ F ≫ label = j := by
  let : Mono i := inferInstanceAs (Mono ((tensorRight J).map j))
  have fatLift : (comparison.flip.horiz_comp sq).HasLift := by
    refine CommSq.HasLift.mk' ⟨b ≫ diagonal, ?_, ?_⟩
    · rw [← Category.assoc, comparison.w, Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
  obtain ⟨F⟩ := ((hasLift_iff_of_categoricalEquivalences comparison
    (categoricalEquivalence_of_rlp_monomorphisms (SSet.coherentIso.rlp_cylinder_fst Boundary))
    (categoricalEquivalence_of_rlp_monomorphisms (SSet.coherentIso.rlp_cylinder_fst Interval))
    p_fibration sq).2 fatLift).exists_lift
  refine ⟨F.l, F.fac_left, F.fac_right, ?_⟩
  rw [← Category.assoc, F.fac_left, Category.assoc, CartesianMonoidalCategory.lift_snd,
    Category.comp_id]

end

end RelativeJoyalLiftTransferExamples
