module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageRetraction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CartesianPointKan
import all LeanFormalizations.Quasicategories.MappingSpaceDuality
import all HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import all HigherToposTheory.Chapter5.FibrantSimplicialCorrespondence

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open MixedSliceCartesian LeftKanExtension

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev Ns := simplicialNerveFunctor.{u}

variable {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedBridge_source (a : C) :
    stdSimplex.δ (1 : Fin 2) ≫ liftedBridge F a =
      SSet.const (ULift.up ((coherentNerveVertexEquiv (simplicialCollage F)).symm
        (SimplicialEnrichedCollage.source F a))) := by
  let i := (1 : Fin 2)
  have h := stdSimplexULiftIso.{u,u+1}.inv.naturality (SimplexCategory.δ i)
  change stdSimplex.δ i ≫ (stdSimplexULiftIso.{u,u+1}.app ⦋1⦌).inv =
    (stdSimplexULiftIso.{u,u+1}.app ⦋0⦌).inv ≫ U.map (stdSimplex.δ i) at h
  have hs : stdSimplex.δ i ≫ (coherentCollageBridge F a).val =
      SSet.const ((coherentNerveVertexEquiv (simplicialCollage F)).symm
        (SimplicialEnrichedCollage.source F a)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (coherentNerveVertexEquiv (simplicialCollage F)).eq_symm_apply.mpr
      (coherentCollageBridge F a).property.1
  rw [liftedBridge, ← Category.assoc, h, Category.assoc, ← Functor.map_comp, hs]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sourceLabel_of_lifted_zero
    (z : (U.obj (Ns.obj (simplicialCollage F))) _⦋0⦌)
    (hz : (p F).app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm 0) :
    ∃ a : C, coherentNerveVertexEquiv (simplicialCollage F) z.down =
      SimplicialEnrichedCollage.source F a := by
  have hp : (p₀ F).app (op ⦋0⦌) z.down = stdSimplex.obj₀Equiv.symm 0 := by
    have hz' := congrArg ULift.down hz
    change ((p₀ F).app (op ⦋0⦌) z.down).down =
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u+1}) _⦋0⦌).down at hz'
    exact ULift.ext hz'
  rw [simplicialCorrespondenceProjection_vertex] at hp
  rcases he : coherentNerveVertexEquiv (simplicialCollage F) z.down with a | b
  · exact ⟨a, rfl⟩
  · rw [he] at hp
    exact ((by decide : (1 : Fin 2) ≠ 0) (stdSimplex.obj₀Equiv.symm.injective hp)).elim

set_option backward.isDefEq.respectTransparency false in
private theorem opEdgeMap_const {X : SSet.{u+1}} (z : X _⦋0⦌) :
    opEdgeMap (SSet.const z : (Δ[1] : SSet.{u+1}) ⟶ X) = SSet.const (opObjEquiv.symm z) := by
  let j := stdSimplex.opIso.{u+1} ⦋0⦌
  let k := stdSimplex.opIso.{u+1} ⦋1⦌
  let t := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u+1})
  let t' := k.inv ≫ opFunctor.map t ≫ j.hom
  calc
    _ = opEdgeMap (t ≫ SSet.const z) := by rw [SSet.comp_const]
    _ = t' ≫ opVertexMap (SSet.const z) := by
      simp only [t', opVertexMap, opEdgeMap, Functor.map_comp, Category.assoc]
      change k.inv ≫ opFunctor.map t ≫ opFunctor.map (SSet.const z) =
        k.inv ≫ opFunctor.map t ≫ j.hom ≫ j.inv ≫ opFunctor.map (SSet.const z)
      rw [Iso.hom_inv_id_assoc]
    _ = _ := by
      rw [opVertexMap, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc, SSet.comp_const]

variable {X : SSet.{u+1}} [X.Quasicategory]
  (x : D) (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) (G : U.obj (Ns.obj D) ⟶ X)

include hD in
/-- The literal right extension of the target diagram is obtained by composing
with the collage retraction. In the opposite it is the specified pointwise
left extension from the reversed old fiber. -/
theorem collageRetraction_isRightKan :
    IsLeftKanFromZeroFiber (oppositeIntervalProjection (p (pointLabel x)))
      (opFunctor.map (U.map (Ns.map (collageRetraction (pointLabel x))) ≫ G)) := by
  let F := pointLabel x
  let T := U.map (Ns.map (collageRetraction F)) ≫ G
  let q := oppositeIntervalProjection (p F)
  let : (Q x).Quasicategory := liftedCollageQuasicategory x hD
  let : (Q x).op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  apply isLeftKanFromZeroFiber_of_cartesianConst
  intro z hz
  let z₀ := opObjEquiv z
  have hz' : q.app (op ⦋0⦌) (opObjEquiv.symm z₀) ≠ stdSimplex.obj₀Equiv.symm 0 := by
    rw [Equiv.symm_apply_apply]
    exact hz
  have hh : (p F).app (op ⦋0⦌) z₀ ≠ stdSimplex.obj₀Equiv.symm 1 := by
    intro h
    exact hz' ((oppositeIntervalProjection_vertex_eq_iff (p F) z₀ 1).2 h)
  have hh₀ : (p F).app (op ⦋0⦌) z₀ = stdSimplex.obj₀Equiv.symm 0 := by
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((p F).app (op ⦋0⦌) z₀)
    fin_cases i
    · exact hi.symm
    · exact (hh hi.symm).elim
  obtain ⟨a, ha⟩ := sourceLabel_of_lifted_zero F z₀ hh₀
  let e := liftedBridge F a
  let w := G.app (op ⦋0⦌) (ULift.up ((coherentNerveVertexEquiv D).symm x))
  refine ⟨opEdgeMap e, opObjEquiv.symm w, opEdgeMap_comp_oppositeIntervalProjection _ _ (liftedBridge_over F a),
    ?_, (isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection _ _).1
      (liftedBridge_isCocartesian F pointLocallyKan hD a), ?_⟩
  · change stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap e = _
    rw [opEdgeMap_endpoint, show (0 : Fin 2).rev = 1 from rfl]
    have hE := liftedBridge_source F a
    rw [← ha, Equiv.symm_apply_apply] at hE
    change _ = SSet.yonedaEquiv.symm z
    rw [hE, opVertexMap]
    change (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const z₀ : Δ[0] ⟶ Q x) = _
    rw [opPoint_diagram_eq, Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
  · change opEdgeMap e ≫ opFunctor.map T = _
    rw [← opEdgeMap_comp]
    have heT : e ≫ T = SSet.const w := by
      dsimp only [T]
      rw [← Category.assoc, liftedBridge_comp_retraction]
      exact SSet.const_comp _ _
    rw [heT, opEdgeMap_const]

end
end HigherToposTheory
