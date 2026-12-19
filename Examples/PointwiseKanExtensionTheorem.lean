module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

open CategoryTheory Limits MonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories
  (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms)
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

private theorem projection_colimit {K : SSet.{1}} (c : simplicialJoin K Δ[0] ⟶ Total) :
    IsRelativeColimitDiagram projection c := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{1})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion _
  exact (isRelativeColimitDiagram_iff_rlp _ _).2
    (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms _ _ _ projection_lifts)

private theorem cones : HasRelativeCommaColimits ends original projection base := by
  intro x
  let c := label (inducedCommaCone ends base x)
  refine ⟨c, ?_, label_projection _, projection_colimit _⟩
  change simplicialJoinInl (commaLink ends x) Δ[0] ≫
      label (linkEvaluation (fullSubcategory Triangle ends).ι (SSet.yonedaEquiv.symm x) ≫ base) =
    linkProjection (fullSubcategory Triangle ends).ι (SSet.yonedaEquiv.symm x) ≫ original
  rw [comp_label, comp_label, ← Category.assoc, linkEvaluation_inl, Category.assoc]

private abbrev middle : Triangle _⦋0⦌ :=
  SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))

-- The full subcategory contains the endpoints of the triangle. The base collapses its
-- edge 1 → 2. Apply the forward direction over the coherent-cylinder projection,
-- check the cone apex above vertex 1, and recover the comma colimits by the reverse direction.
example :
    ∃ F : Triangle ⟶ Total, IsPointwiseRelativeLeftKanExtension ends original projection base F ∧
      HasRelativeCommaColimits ends original projection base ∧
      simplicialJoinInr (commaLink ends middle) Δ[0] ≫ inducedCommaCone ends F middle ≫ projection =
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
  have hIff := exists_pointwiseRelativeLeftKanExtension_iff ends original projection base
    projection_categoricalFibration (label_projection _)
  obtain ⟨F, hF⟩ := hIff.mpr cones
  refine ⟨F, hF, hIff.mp ⟨F, hF⟩, ?_⟩
  change simplicialJoinInr _ _ ≫
    (linkEvaluation (fullSubcategory Triangle ends).ι (SSet.yonedaEquiv.symm middle) ≫ F) ≫
      projection = _
  rw [Category.assoc, hF.base_eq, ← Category.assoc, linkEvaluation_inr, Equiv.symm_apply_apply]
  rw [← SSet.stdSimplex.map_comp]
  exact congrArg (SSet.stdSimplex.{1}.map) (by decide)

end

end HigherToposTheory.PointwiseKanExtension.Examples
