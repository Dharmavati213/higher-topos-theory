module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionRelativeCells
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

/-!
Attach the one-dimensional link cell over the projection `Δ¹ × J → Δ¹`, where `J`
is the coherent interval. The map to the base is the link evaluation of the identity
simplex of `Δ¹`. In particular the prescribed base on the right factor is a nondegenerate
edge. The filler retains both the joined boundary and the comma cone at its first vertex.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open LeanFormalizations.Quasicategories
  (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev Point : SSet.{0} := Δ[0]
private abbrev Interval : SSet.{0} := Δ[1]
private abbrev Total : SSet.{0} := Interval ⊗ coherentIso
private abbrev projection : Total ⟶ Interval := CartesianMonoidalCategory.fst _ _
private abbrev inclusion : Point ⟶ Interval := firstVertex 1
private abbrev σ : (Δ[1] : SSet.{0}) ⟶ Interval := 𝟙 _
private abbrev r := linkRestrict inclusion σ (firstVertex 1)

private def label {X : SSet.{0}} (a : X ⟶ Interval) : X ⟶ Total :=
  CartesianMonoidalCategory.lift a (SSet.const coherentIso.x₀)

private theorem label_projection {X : SSet.{0}} (a : X ⟶ Interval) :
    label a ≫ projection = a := CartesianMonoidalCategory.lift_fst _ _

private theorem comp_label {X Y : SSet.{0}} (a : X ⟶ Y) (b : Y ⟶ Interval) :
    a ≫ label b = label (a ≫ b) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [label]
  · simp [label, SSet.comp_const]

private abbrev F := label inclusion
private abbrev base := linkEvaluation inclusion σ
private abbrev commaCone := label (linkEvaluation inclusion (firstVertex 1 ≫ σ))
private abbrev boundary := label (linkCellBoundary inclusion 0 σ ≫ base)

theorem relativeLinkCell_over_identity_edge :
    ∃ f : simplicialJoin (relativeLink inclusion σ) Δ[1] ⟶ Total,
      linkCellBoundary inclusion 0 σ ≫ f = boundary ∧ f ≫ projection = base ∧
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ firstVertex 1) ≫ f =
        simplicialJoinBifunctor.map (r ×ₘ 𝟙 _) ≫ commaCone ∧
      simplicialJoinInr _ _ ≫ f ≫ projection = 𝟙 Interval := by
  have hp := coherentIso.rlp_cylinder_fst Interval
  let : SSet.InnerFibration projection :=
    (SSet.innerFibration_iff _).2
      (MorphismProperty.antitone_rlp SSet.innerHornInclusions_le_monomorphisms _ hp)
  let : Interval.Quasicategory := quasicategory_stdSimplex 1
  let : Mono (simplicialJoinInl (relativeLink inclusion (firstVertex 1 ≫ σ)) Point) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion _
  have hc : IsRelativeColimitDiagram projection commaCone :=
    (isRelativeColimitDiagram_iff_rlp _ _).2
      (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms _ _ _ hp)
  have hcF : simplicialJoinInl _ _ ≫ commaCone =
      linkProjection inclusion (firstVertex 1 ≫ σ) ≫ F := by
    simp only [commaCone, F, comp_label, linkEvaluation_inl]
  have hfirst : simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap 0) ≫ boundary =
      simplicialJoinBifunctor.map (r ×ₘ 𝟙 _) ≫ commaCone := by
    dsimp only [boundary, commaCone, base, linkCellBoundary]
    simp only [comp_label]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      boundaryFirstVertexMap_ι, linkEvaluation_restrict]
  obtain ⟨f, hf, hbase, hvertex, _⟩ := exists_relativeLinkCellExtension
    inclusion F projection 0 σ commaCone hc hcF boundary base (label_projection _) hfirst
  exact ⟨f, hf, hbase, hvertex, by rw [hbase, linkEvaluation_inr]⟩

end

end HigherToposTheory.PointwiseKanExtension.Examples
