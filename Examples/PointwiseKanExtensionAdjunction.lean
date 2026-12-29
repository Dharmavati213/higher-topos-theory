module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
The full endpoint subcategory of a triangle omits its middle vertex. The
base diagram collapses one edge. The coCartesian correspondence, the
strict section equation, and the right mapping-space comparison in
degrees zero and one use the same section.
-/

open CategoryTheory MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.AdjunctionExamples

noncomputable section

private abbrev B := (Δ[2] : SSet.{1})
private abbrev E := (Δ[1] : SSet.{1})
private abbrev D := E ⊗ SSet.coherentIso.{1}
private abbrev p : D ⟶ E := fst _ _
private def base : B ⟶ E := SSet.stdSimplex.map (SimplexCategory.σ 0)

private def ends : ObjectProperty B.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) ≠ 1

private abbrev i := (fullSubcategory B ends).ι

example : SSet.stdSimplex.obj₀Equiv.symm 1 ∉ (fullSubcategory B ends).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  change ¬ (SSet.stdSimplex.obj₀Equiv (SSet.stdSimplex.obj₀Equiv.symm 1) ≠ 1)
  rw [Equiv.apply_symm_apply, not_not]

private theorem p_lifts : (monomorphisms SSet.{1}).rlp p := SSet.coherentIso.rlp_cylinder_fst E
private theorem p_categorical : SSet.categoricalFibrations p := fun _ _ k hk ↦ p_lifts k hk.1

private instance : SSet.InnerFibration p :=
  ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).1 p_categorical).1

private instance : D.Quasicategory := SSet.quasicategory_of_innerFibration p

private theorem all_extend : HasPointwiseExtensions ends p base := by
  intro F₀ h
  let sq : CommSq F₀ i p base := ⟨h⟩
  let : HasLiftingProperty i p := p_lifts i inferInstance
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, fun x ↦ ?_⟩
  apply (isRelativeColimitDiagram_iff_rlp p _).2
  exact (HigherToposTheory.isRelativeColimitDiagram_iff_shared p _).1
    (isRelativeColimitDiagram_of_trivialKanFibrations (by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      exact p_lifts)
      (inducedCommaCone ends sq.lift x))

private def F : (sectionSpace p (i ≫ base)) _⦋0⦌ :=
  (strictSectionVertexEquiv p (i ≫ base)).symm
    ⟨lift (i ≫ base) (SSet.const SSet.coherentIso.x₀), CartesianMonoidalCategory.lift_fst _ _⟩

private def G : (sectionSpace p base) _⦋0⦌ :=
  (strictSectionVertexEquiv p base).symm
    ⟨lift base (SSet.const SSet.coherentIso.x₁), CartesianMonoidalCategory.lift_fst _ _⟩

example : ∃ (s : sectionSpace p (i ≫ base) ⟶ sectionSpace p base)
    (hs : s ≫ sectionSpaceRestriction i p base = 𝟙 _),
    IsQuasicategoryLeftAdjoint s (sectionSpaceRestriction i p base) ∧
    HasLiftingProperty (SSet.boundary 0).ι (pointwiseSectionRightMappingSpaceMap ends p base s hs F G) ∧
    HasLiftingProperty (SSet.boundary 1).ι (pointwiseSectionRightMappingSpaceMap ends p base s hs F G) ∧
    IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (pointwiseSectionRightMappingSpaceMap ends p base s hs F G)) := by
  obtain ⟨s, hAdj, hs, himage⟩ :=
    exists_pointwiseKanExtensionSection_leftAdjoint ends p base p_categorical all_extend
  have hmap := trivialKanFibrations_pointwiseSectionRightMappingSpaceMap ends p base
    p_categorical s hs himage F G
  exact ⟨s, hs, hAdj, (trivialKanFibrations_iff _).1 hmap 0,
    (trivialKanFibrations_iff _).1 hmap 1,
    isIso_toKanHomotopyCategory_map_pointwiseSectionRightMappingSpaceMap ends p base
      p_categorical s hs himage F G⟩

end

end HigherToposTheory.PointwiseKanExtension.AdjunctionExamples
