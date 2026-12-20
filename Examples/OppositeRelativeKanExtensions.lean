module

import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

open CategoryTheory Limits MonoidalCategory MorphismProperty
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev Triangle := (Δ[2] : SSet.{1})
private abbrev Interval := (Δ[1] : SSet.{1})
private abbrev Total := Interval ⊗ SSet.coherentIso
private abbrev projection : Total ⟶ Interval := CartesianMonoidalCategory.fst _ _

private def ends : ObjectProperty Triangle.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) ≠ 1

private abbrev base : Triangle ⟶ Interval := SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

private def label {X : SSet.{1}} (a : X ⟶ Interval) : X ⟶ Total :=
  CartesianMonoidalCategory.lift a (SSet.const SSet.coherentIso.x₀)

private theorem label_projection {X : SSet.{1}} (a : X ⟶ Interval) :
    label a ≫ projection = a := CartesianMonoidalCategory.lift_fst _ _

private theorem comp_label {X Y : SSet.{1}} (a : X ⟶ Y) (b : Y ⟶ Interval) :
    a ≫ label b = label (a ≫ b) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [label]
  · simp [label, SSet.comp_const]

private abbrev original := label ((fullSubcategory Triangle ends).ι ≫ base)

private theorem projection_lifts : (monomorphisms SSet.{1}).rlp projection :=
  SSet.coherentIso.rlp_cylinder_fst Interval

private theorem projection_categoricalFibration : SSet.categoricalFibrations projection :=
  fun _ _ _ h ↦ projection_lifts _ h.1

private theorem projection_limit {K : SSet.{1}} (c : simplicialJoin Δ[0] K ⟶ Total) :
    IsRelativeLimitDiagram projection c := by
  have hp := (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff projection).2 projection_lifts
  let : Mono (simplicialJoinInl K.op (Δ[0] : SSet.{1})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion _
  let q : simplicialJoin K.op (Δ[0] : SSet.{1}) ⟶ Total.op := oppositeLimitConeDiagram c
  exact (isRelativeColimitDiagram_iff_rlp _ q).2
    (LeanFormalizations.Quasicategories.rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms
      (simplicialJoinInl K.op Δ[0]) q _ hp)

private theorem cones : HasRelativeCommaLimits ends original projection base := by
  intro x
  let c := label (inducedRightCommaCone ends base x)
  refine ⟨c, ?_, label_projection _, projection_limit _⟩
  change simplicialJoinInr Δ[0] (rightCommaLink ends x) ≫
      label (coLinkEvaluation (fullSubcategory Triangle ends).ι (SSet.yonedaEquiv.symm x) ≫ base) =
    coLinkProjection (fullSubcategory Triangle ends).ι (SSet.yonedaEquiv.symm x) ≫ original
  rw [comp_label, comp_label, coLinkEvaluation_inr_assoc]

private abbrev middle : Triangle _⦋0⦌ :=
  SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))

-- The included endpoints of the triangle keep their given labels. At the outside
-- middle vertex the outgoing comma cone projects to its specified value over the
-- collapsed base. Reversing the extension gives the strict left Kan extension.
example :
    ∃ F : Triangle ⟶ Total,
      IsPointwiseRelativeRightKanExtension ends original projection base F ∧
      IsPointwiseRelativeLeftKanExtension (oppositeObjectProperty ends)
        (oppositeFullSubcategoryDiagram ends original) (SSet.opFunctor.map projection)
        (SSet.opFunctor.map base) (SSet.opFunctor.map F) ∧
      simplicialJoinInl Δ[0] (rightCommaLink ends middle) ≫ inducedRightCommaCone ends F middle ≫
        projection = SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
  let : SSet.InnerFibration projection :=
    ((SSet.quasicategoryIsofibrations_iff projection).1
      (SSet.categoricalFibrations_le_quasicategoryIsofibrations projection
        projection_categoricalFibration)).1
  obtain ⟨F, hF⟩ := (exists_pointwiseRelativeRightKanExtension_iff ends original projection base
    projection_categoricalFibration (label_projection _)).2 cones
  refine ⟨F, hF, (isPointwiseRelativeRightKanExtension_iff_opposite ends original projection base F).1 hF, ?_⟩
  change simplicialJoinInl Δ[0] _ ≫
    (coLinkEvaluation (fullSubcategory Triangle ends).ι (SSet.yonedaEquiv.symm middle) ≫ F) ≫ projection = _
  simp only [Category.assoc, hF.base_eq, coLinkEvaluation_inl_assoc, Equiv.symm_apply_apply,
    ← SSet.stdSimplex.map_comp]
  exact congrArg (SSet.stdSimplex.{1}.map) (by decide)

end

end HigherToposTheory.PointwiseKanExtension.Examples
