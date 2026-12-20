module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection

/-!
The endpoint subcategory of a triangle omits its middle vertex. The base
diagram collapses one edge of the triangle, and the section is tested on
the full fixed-base restriction and on its essential image.
-/

open CategoryTheory MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.SectionExamples

noncomputable section

private abbrev B := (Δ[2] : SSet.{1})
private abbrev E := (Δ[1] : SSet.{1})
private abbrev p : E ⟶ E := 𝟙 E
private def G : B ⟶ E := SSet.stdSimplex.map (SimplexCategory.σ 0)

private def ends : ObjectProperty B.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) ≠ 1

private abbrev i := (fullSubcategory B ends).ι

example : SSet.stdSimplex.obj₀Equiv.symm 1 ∉ (fullSubcategory B ends).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  change ¬ (SSet.stdSimplex.obj₀Equiv (SSet.stdSimplex.obj₀Equiv.symm 1) ≠ 1)
  rw [Equiv.apply_symm_apply, not_not]

private theorem p_lifts : (monomorphisms SSet.{1}).rlp p := rlp_of_isIso _ _
private theorem p_categorical : SSet.categoricalFibrations p := fun _ _ k hk ↦ p_lifts k hk.1

private theorem G_pointwise :
    IsPointwiseRelativeLeftKanExtension ends (i ≫ G) p G G := by
  refine ⟨rfl, Category.comp_id _, fun x ↦ ?_⟩
  apply (isRelativeColimitDiagram_iff_rlp p _).2
  exact (HigherToposTheory.isRelativeColimitDiagram_iff_shared p _).1
    (isRelativeColimitDiagram_of_trivialKanFibrations (trivialKanFibrations.of_isIso p)
      (inducedCommaCone ends G x))

private theorem all_extend : HasPointwiseExtensions ends p G := by
  intro F₀ h
  have h₀ : F₀ = i ≫ G := (Category.comp_id _).symm.trans h
  subst F₀
  exact ⟨G, G_pointwise⟩

private def baseVertex : (sectionSpace p G) _⦋0⦌ :=
  (strictSectionVertexEquiv p G).symm ⟨G, Category.comp_id _⟩

example : ∃ s : sectionSpace p (i ≫ G) ⟶ sectionSpace p G,
    s ≫ sectionSpaceRestriction i p G = 𝟙 _ ∧
    (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects ends p G ∧
    (SSet.mapHomotopyCategory s).essImage (SSet.HomotopyCategory.mk baseVertex) := by
  obtain ⟨s, hs, himage⟩ := exists_pointwiseKanExtensionSection ends p G p_categorical all_extend
  refine ⟨s, hs, himage, ?_⟩
  rw [himage]
  apply (mem_fullSubcategory_obj_zero (pointwiseExtensionObjects ends p G) _).1
  rw [mem_pointwiseExtensions_vertex]
  have h := congrArg Subtype.val
    ((strictSectionVertexEquiv p G).apply_symm_apply ⟨G, Category.comp_id _⟩)
  rw [show (strictSectionVertexEquiv p G baseVertex).val = G from h]
  exact G_pointwise

end

end HigherToposTheory.PointwiseKanExtension.SectionExamples
