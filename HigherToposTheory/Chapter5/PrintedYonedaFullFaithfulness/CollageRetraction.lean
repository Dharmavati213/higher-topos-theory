module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CocartesianULift
import all LeanFormalizations.Quasicategories.FilteredUniverse
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import LeanFormalizations.Quasicategories.CocartesianComposition

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)

set_option backward.isDefEq.respectTransparency false in
private def identityCounit :
    GradedNatTrans (𝟙_ (Center SSet.{u})) F (F.comp SSet.{u} (𝟙 D)) where
  app a := eId SSet.{u} (F.obj a)
  naturality a b := by
    change _ ≫ (F.map a b ⊗ₘ eId SSet.{u} (F.obj b)) ≫ eComp SSet.{u} (F.obj a) (F.obj b) (F.obj b) =
      (eId SSet.{u} (F.obj a) ⊗ₘ (F.map a b ≫ 𝟙 _)) ≫ eComp SSet.{u} (F.obj a) (F.obj a) (F.obj b)
    rw [Category.comp_id]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, f⟩
    exact (cmp_id ((F.map a b).app n f)).trans (id_cmp ((F.map a b).app n f)).symm

/-- Retract the collage onto the original target category. It sends the new
source object to its representing object and the actual bridge to its identity. -/
def collageRetraction : simplicialCollage F ⟶ D :=
  SimplicialEnrichedCollage.desc F F (𝟙 D) (identityCounit F)

theorem collageTarget_comp_retraction : collageTarget F ≫ collageRetraction F = 𝟙 D :=
  SimplicialEnrichedCollage.targetInclusion_comp_desc _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem coherentCollageBridge_comp_retraction (a : C) :
    (coherentCollageBridge F a).val ≫ simplicialNerveFunctor.map (collageRetraction F) =
      SSet.const ((coherentNerveVertexEquiv D).symm (F.obj a)) := by
  let x := F.obj a
  let v := (coherentNerveVertexEquiv D).symm x
  have hv : v.obj ⟨⟨0⟩⟩ = x :=
    (coherentNerveVertexEquiv_eval v).symm.trans (Equiv.apply_symm_apply _ _)
  let e : CoherentNerveEdge x x := ⟨SSet.const v, by simp [SSet.yonedaEquiv_const, v]⟩
  let b := (coherentCollageBridge F a).map (collageRetraction F)
  change b.val = e.val
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv x x).injective
  change coherentNerveEdgeEquiv _ _ b = coherentNerveEdgeEquiv x x e
  dsimp only [b]
  rw [coherentNerveEdgeEquiv_const v hv e rfl, coherentNerveEdgeEquiv_naturality,
    coherentNerveEdgeEquiv_coherentCollageBridge, ← unitHomEquiv_comp]
  exact congrArg (SSet.unitHomEquiv _) (SimplicialEnrichedCollage.mixedEdge_desc _ _ _ _ a)

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev Ns := simplicialNerveFunctor.{u}

private def liftedBridge (a : C) :
    (Δ[1] : SSet.{u+1}) ⟶ U.obj (Ns.obj (simplicialCollage F)) :=
  (stdSimplexULiftIso.{u,u+1}.app ⦋1⦌).inv ≫ U.map (coherentCollageBridge F a).val

set_option backward.isDefEq.respectTransparency false in
private theorem liftedBridge_over (a : C) : liftedBridge F a ≫ p F = 𝟙 _ := by
  have h : (coherentCollageBridge F a).val ≫ p₀ F = 𝟙 _ := by
    rw [← coherentCollageCylinder_vertical, Category.assoc, cylinderLeft_over,
      CartesianMonoidalCategory.lift_snd]
  rw [liftedBridge, Category.assoc, ← Functor.map_comp_assoc, h, U.map_id, Category.id_comp]
  exact intervalLiftIso.inv_hom_id

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem liftedBridge_isCocartesian
    (hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) (a : C) :
    IsCocartesianEdge (p F) (liftedBridge F a) := by
  apply (isCocartesianEdge_iff_shared _ _).2
  let e := (coherentCollageBridge F a).val
  have he : IsCocartesianEdge (p₀ F) e :=
    cocartesian_mixedEdge F (collage_kan F hC hD) a
  have hs : LeanFormalizations.Quasicategories.IsCocartesianEdge (p₀ F) e :=
    (isCocartesianEdge_iff_shared (p₀ F) e).1 he
  have hl := isCocartesianEdge_ulift.{u,u+1} (p₀ F) e hs
  have heq : (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.map e = liftedBridge F a := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    unfold liftedBridge
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    with_unfolding_all rfl
  rw [heq] at hl
  refine LeanFormalizations.Quasicategories.isCocartesianEdge_comp (U.map (p₀ F))
    intervalLiftIso.hom (liftedBridge F a) hl ?_
  apply (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).2
  exact (isCartesianEdge_iff_shared _ _).1 (isCartesianEdge_of_isIso _ _)

private theorem liftedBridge_comp_retraction (a : C) :
    liftedBridge F a ≫ U.map (Ns.map (collageRetraction F)) =
      SSet.const (ULift.up ((coherentNerveVertexEquiv D).symm (F.obj a))) := by
  rw [liftedBridge, Category.assoc, ← Functor.map_comp, coherentCollageBridge_comp_retraction]
  rfl

end
end HigherToposTheory
