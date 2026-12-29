module

import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianBaseChange

open HigherToposTheory CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]

private def productCorrespondence : IntervalCorrespondence I I where
  total := I ⊗ I
  projection := snd I I
  source := (productFiberIso I 0).hom
  target := (productFiberIso I 1).hom
  sourceEquivalence := MorphismProperty.of_isIso _ _
  targetEquivalence := MorphismProperty.of_isIso _ _

private theorem productPullback :
    IsPullback (fst I I) (snd I I) (terminal.from I) (terminal.from I) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct I I) terminalIsTerminal

private theorem product_associated :
    productCorrespondence.IsAssociatedLeft (𝟙 I) := by
  refine ⟨⟨𝟙 _, Category.id_comp _, ?_, ?_⟩, ?_⟩
  · change IntervalCorrespondence.intervalFace I 0 ≫ 𝟙 _ =
      (productFiberIso I 0).hom ≫ pullback.fst _ _
    rw [Category.comp_id, productFiberIso, pullback.lift_fst]
  · change IntervalCorrespondence.intervalFace I 1 ≫ 𝟙 _ =
      𝟙 I ≫ (productFiberIso I 1).hom ≫ pullback.fst _ _
    rw [Category.comp_id, Category.id_comp, productFiberIso, pullback.lift_fst]
  · intro x
    change IsCocartesianEdge (snd I I) (IntervalCorrespondence.intervalEdge x ≫ 𝟙 (I ⊗ I))
    rw [Category.comp_id]
    apply (isCocartesianEdge_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback productPullback
    rw [IntervalCorrespondence.intervalEdge, lift_fst]
    let : (⊤_ SSet.{0}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_const (terminal.from I) x

-- Reversal preserves both endpoints of the identity functor on the walking arrow
-- after exchanging the fibers of its product projection.
example : productCorrespondence.opposite.IsAssociatedRight (opFunctor.map (𝟙 I)) :=
  (productCorrespondence.isAssociatedRight_opposite_iff _).2 product_associated

example : IsCartesianFibration productCorrespondence.opposite.projection := by
  apply productCorrespondence.isCartesianFibration_opposite_iff.2
  exact (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback productPullback
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal))
