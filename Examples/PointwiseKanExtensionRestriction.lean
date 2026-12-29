module

import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

/-!
A proper full subcategory of the triangle omits its middle vertex. The
relative Kan restriction is tested over the map collapsing one edge of
the triangle, with a nonterminal product target.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
  (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms)
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.RestrictionExamples

noncomputable section

private abbrev Triangle := (Δ[2] : SSet.{1})
private abbrev Base := (Δ[1] : SSet.{1})
private abbrev Total := Base ⊗ SSet.coherentIso
private abbrev projection : Total ⟶ Base := fst _ _
private def base : Triangle ⟶ Base := SSet.stdSimplex.map (SimplexCategory.σ 0)

private def ends : ObjectProperty Triangle.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) ≠ 1

private abbrev inclusion := (fullSubcategory Triangle ends).ι

example : SSet.stdSimplex.obj₀Equiv.symm 1 ∉ (fullSubcategory Triangle ends).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  change ¬ (SSet.stdSimplex.obj₀Equiv (SSet.stdSimplex.obj₀Equiv.symm 1) ≠ 1)
  rw [Equiv.apply_symm_apply, not_not]

private theorem projection_lifts : (monomorphisms SSet.{1}).rlp projection :=
  SSet.coherentIso.rlp_cylinder_fst Base

private theorem projection_categorical : SSet.categoricalFibrations projection :=
  fun _ _ i hi ↦ projection_lifts i hi.1

private theorem restriction_trivial : trivialKanFibrations (pointwiseRestriction ends projection base) := by
  let : SSet.InnerFibration projection := ((SSet.quasicategoryIsofibrations_iff projection).1
    (SSet.categoricalFibrations_le_quasicategoryIsofibrations projection projection_categorical)).1
  let : Total.Quasicategory := SSet.quasicategory_of_innerFibration projection
  exact trivialKanFibrations_pointwiseRestriction ends projection base projection_categorical

example : HasLiftingProperty (SSet.boundary 1).ι (pointwiseRestriction ends projection base) :=
  (trivialKanFibrations_iff _).1 restriction_trivial 1

private def F : Triangle ⟶ Total := lift base (SSet.const SSet.coherentIso.x₁)

private theorem F_pointwise : IsPointwiseRelativeLeftKanExtension ends
    (inclusion ≫ F) projection base F := by
  refine ⟨rfl, CartesianMonoidalCategory.lift_fst _ _, fun x ↦ ?_⟩
  let : Mono (simplicialJoinInl (commaLink ends x) (Δ[0] : SSet.{1})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion _
  exact (isRelativeColimitDiagram_iff_rlp _ _).2
    (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms _ _ _ projection_lifts)

private def targetVertex :
    (commaColimitDiagrams ends projection base : SSet.{1}) _⦋0⦌ := by
  let e := strictSectionVertexEquiv projection (inclusion ≫ base)
  let F₀ : {F₀ : (fullSubcategory Triangle ends : SSet.{1}) ⟶ Total //
      F₀ ≫ projection = inclusion ≫ base} :=
    ⟨inclusion ≫ F, by rw [Category.assoc, F_pointwise.base_eq]⟩
  refine ⟨e.symm F₀, (mem_commaColimitDiagrams_vertex _ _ _ _).2 ?_⟩
  change HasRelativeCommaColimits ends (e (e.symm F₀)).val projection base
  rw [Equiv.apply_symm_apply]
  exact F_pointwise.hasRelativeCommaColimits

example : ∃ x, (pointwiseRestriction ends projection base).app (op ⦋0⦌) x = targetVertex :=
  pointwiseRestriction_surjective_vertices ends projection base projection_categorical targetVertex

end

end HigherToposTheory.PointwiseKanExtension.RestrictionExamples
