module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import HigherToposTheory.Chapter4.GeneralLeftKanExtension
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.PointwiseKanExtensionAdjunction
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension LeftKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso)

variable {B D : SSet.{u+1}} [B.Quasicategory] [D.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
  (F G : B ⟶ D)

set_option backward.isDefEq.respectTransparency false in
/-- The absolute function-space restriction out of an actual pointwise
left Kan extension lifts against every standard boundary. -/
theorem trivialKanFibrations_rightMappingSpace_pre_of_pointwise
    (hf : IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ F)
      (terminal.from D) (terminal.from B) F) :
    trivialKanFibrations (rightMappingSpaceMap ((pre (fullSubcategory B P).ι).app D)
      (functionSpaceVertexEquiv B D F) (functionSpaceVertexEquiv B D G)) := by
  let T := (⊤_ SSet.{u+1})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let p := terminal.from D
  let g := terminal.from B
  let i := (fullSubcategory B P).ι
  let E := terminalSectionSpaceIso (D := D) g
  let E' := terminalSectionSpaceIso (D := D) (i ≫ g)
  let r := sectionSpaceRestriction i p g
  let s := (pre i).app D
  let f := functionSpaceVertexEquiv B D F
  let t := functionSpaceVertexEquiv B D G
  let f' := E.inv.app (op ⦋0⦌) f
  let t' := E.inv.app (op ⦋0⦌) t
  have hF' : E.hom.app (op ⦋0⦌) f' = f := by simp [f']
  have hG' : E.hom.app (op ⦋0⦌) t' = t := by simp [t']
  have hF : (strictSectionVertexEquiv p g f').val = F := by
    apply (functionSpaceVertexEquiv B D).injective
    exact (strictSectionVertex_projection p g f').trans hF'
  let hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hRel : IsPointwiseRelativeLeftKanExtension P
      (i ≫ (strictSectionVertexEquiv p g f').val) p g (strictSectionVertexEquiv p g f').val := by
    rwa [hF]
  have h0 := trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise P p g hp f' t' hRel
  have hsq : E.hom ≫ s = r ≫ E'.hom := (pullback.lift_fst _ _ _).symm
  have h1 : trivialKanFibrations (rightMappingSpaceMap (E.hom ≫ s) f' t') := by
    rw [hsq, rightMappingMap_comp]
    exact trivialKanFibrations.comp_mem _ _ h0
      (let : IsIso (rightMappingSpaceMap E'.hom (r.app (op ⦋0⦌) f') (r.app (op ⦋0⦌) t')) :=
        isIso_rightMappingSpaceMap_of_iso E' _ _
       MorphismProperty.of_isIso _ _)
  rw [rightMappingMap_comp] at h1
  let : IsIso (rightMappingSpaceMap E.hom f' t') := isIso_rightMappingSpaceMap_of_iso E _ _
  have h2 := (trivialKanFibrations.cancel_left_of_respectsIso (rightMappingSpaceMap E.hom f' t') _).1 h1
  change trivialKanFibrations (rightMappingSpaceMap s
    (E.hom.app (op ⦋0⦌) f') (E.hom.app (op ⦋0⦌) t')) at h2
  rwa [hF', hG'] at h2

set_option backward.isDefEq.respectTransparency false in
/-- The analogous result for the literal strict pullback at zero. -/
theorem trivialKanFibrations_rightMappingSpace_pre_zeroFiber (p : B ⟶ Δ[1])
    (hf : IsLeftKanFromZeroFiber p F) :
    trivialKanFibrations (rightMappingSpaceMap ((pre (zeroFiberInclusion p)).app D)
      (functionSpaceVertexEquiv B D F) (functionSpaceVertexEquiv B D G)) := by
  let E := zeroFiberIsoFullSubcategory p
  let i := (fullSubcategory B (zeroVertices p)).ι
  have h := trivialKanFibrations_rightMappingSpace_pre_of_pointwise (zeroVertices p) F G
    ((isLeftKanFromZeroFiber_iff_pointwise p F).1 hf)
  have hh : ((pre (zeroFiberInclusion p)).app D) = (pre i).app D ≫ (pre E.hom).app D := by
    rw [← NatTrans.comp_app, ← pre_map, zeroFiberIsoFullSubcategory_hom_ι]
  let J : (ihom (fullSubcategory B (zeroVertices p) : SSet.{u+1})).obj D ≅
      (ihom (zeroFiber p)).obj D :=
    { hom := (pre E.hom).app D
      inv := (pre E.inv).app D
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, E.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, E.hom_inv_id, pre_id]; rfl }
  rw [hh, rightMappingMap_comp]
  refine trivialKanFibrations.comp_mem _ _ h ?_
  let : IsIso (rightMappingSpaceMap J.hom
      (((pre i).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv B D F))
      (((pre i).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv B D G))) :=
    isIso_rightMappingSpaceMap_of_iso J _ _
  exact MorphismProperty.of_isIso _ _

end
end HigherToposTheory
