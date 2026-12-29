module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageRetraction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageRightKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open LeftKanExtension

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev Ns := simplicialNerveFunctor.{u}

private def preIso {A B Z : SSet.{u+1}} (e : A ≅ B) :
    (ihom B).obj Z ≅ (ihom A).obj Z :=
  { hom := (pre e.hom).app Z
    inv := (pre e.inv).app Z
    hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]; rfl
    inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]; rfl }

private abbrev ΔPoint : (Δ[0] : SSet.{u+1}) _⦋0⦌ := yonedaEquiv (𝟙 _)

private def pointEvalIso (Z : SSet.{u+1}) : (ihom (Δ[0] : SSet.{u+1})).obj Z ≅ Z :=
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  preIso e.symm ≪≫ (unitNatIso.app Z).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pointEvalIso_hom (Z : SSet.{u+1}) :
    (pointEvalIso Z).hom = evalAtVertex ΔPoint Z := by
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u+1}))
  change (pre e.inv).app Z ≫ unitNatIso.inv.app Z = _
  have h := comp_evalAtVertex ΔPoint (𝟙 ((ihom (Δ[0] : SSet.{u+1})).obj Z))
  simp only [Category.id_comp, uncurry_id_eq_ev] at h
  rw [comp_unitNatIso_inv_app, uncurry_pre, h]
  rw [← Category.assoc]
  congr 1

variable {D : SmallSimplicialCategory.{u}} (x : D) (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)
  (G : U.obj (Ns.obj D) ⟶ spaces.{u})

private abbrev inclusion := U.map (Ns.map (collageTarget (pointLabel x)))
private abbrev r := U.map (Ns.map (collageRetraction (pointLabel x)))
private abbrev H := liftedCollageCover x hD
private abbrev J := r x ≫ G
private abbrev f := functionSpaceVertexEquiv (Q x) spaces.{u} (H x hD)
private abbrev g := functionSpaceVertexEquiv (Q x) spaces.{u} (J x G)

private def liftedCollageOneIso : U.obj (Ns.obj D) ≅ correspondenceFiber (p (pointLabel x)) 1 :=
  U.mapIso (asIso (coherentCollageCorrespondence (pointLabel x)).target) ≪≫
    liftedCollageFiberIso (pointLabel x) 1

set_option backward.isDefEq.respectTransparency false in
private theorem liftedCollageOneIso_inclusion :
    (liftedCollageOneIso x).hom ≫ pullback.fst (p (pointLabel x))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u+1}) ⟶ Δ[1]) = inclusion x := by
  rw [liftedCollageOneIso, Iso.trans_hom, Category.assoc, liftedCollageFiberIso_fst]
  let F := pointLabel x
  change U.map (coherentCollageTargetFiberMap F) ≫
    U.map (pullback.fst (p₀ F) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) = _
  rw [← Functor.map_comp]
  exact congrArg U.map (coherentCollageCorrespondence_targetInclusion F)

/-- Restriction to the old target block is a geometric equivalence on the
actual right mapping spaces into the retracted diagram. -/
theorem geometric_collageRightMapping_old :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap ((pre (inclusion x)).app spaces.{u})
      (f x hD) (g x G)) := by
  let : (Q x).Quasicategory := liftedCollageQuasicategory x hD
  have hW := geometric_rightMappingSpace_pre_oneFiber (p (pointLabel x)) (H x hD) (J x G)
    (collageRetraction_isRightKan x hD G)
  let E := liftedCollageOneIso x
  let i := pullback.fst (p (pointLabel x))
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u+1}) ⟶ Δ[1])
  let e := preIso (Z := spaces.{u}) E
  have hi : ((pre (inclusion x)).app spaces.{u}) = ((pre i).app spaces.{u}) ≫ e.hom := by
    change _ = _ ≫ ((pre E.hom).app spaces.{u})
    rw [← NatTrans.comp_app, ← pre_map]
    exact congrArg (fun k ↦ (pre k).app spaces.{u}) (liftedCollageOneIso_inclusion x).symm
  have h₀ : simplicialGeometricWeakEquivalences (rightMappingSpaceMap
      (((pre i).app spaces.{u}) ≫ e.hom) (f x hD) (g x G)) := by
    rw [rightMappingMap_comp]
    refine simplicialGeometricWeakEquivalences.comp_mem _ _ hW ?_
    let : IsIso (rightMappingSpaceMap e.hom (((pre i).app spaces.{u}).app (op ⦋0⦌) (f x hD))
        (((pre i).app spaces.{u}).app (op ⦋0⦌) (g x G))) :=
      isIso_rightMappingSpaceMap_of_iso e _ _
    exact MorphismProperty.of_isIso _ _
  exact (congrArg (fun k ↦ simplicialGeometricWeakEquivalences (rightMappingSpaceMap k (f x hD) (g x G))) hi).mpr h₀

/-- Evaluation at the added point is a geometric equivalence on the original
right mapping space out of the extended representable. -/
theorem geometric_collageRightMapping_point :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap
      (evalAtVertex (collageSourceVertex x) spaces.{u}) (f x hD) (g x G)) := by
  let P := p (pointLabel x)
  let : (Q x).Quasicategory := liftedCollageQuasicategory x hD
  let E := liftedCollageZeroIso x
  let e := (preIso (Z := spaces.{u}) E) ≪≫ pointEvalIso spaces.{u}
  let i := zeroFiberInclusion P
  have hW := trivialKanFibrations_rightMappingSpace_pre_zeroFiber (H x hD) (J x G) P
    (liftedCollageCover_isLeftKan x hD)
  have hGeom : simplicialGeometricWeakEquivalences (rightMappingSpaceMap ((pre i).app spaces.{u})
      (f x hD) (g x G)) := by
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact hW
  have hEq : ((pre i).app spaces.{u}) ≫ e.hom =
      evalAtVertex (collageSourceVertex x) spaces.{u} := by
    change ((pre i).app spaces.{u}) ≫ ((pre E.hom).app spaces.{u}) ≫ (pointEvalIso spaces.{u}).hom = _
    rw [pointEvalIso_hom, ParametrizedFatOvercategory.pre_eval, ParametrizedFatOvercategory.pre_eval]
    congr 1
  have h₀ : simplicialGeometricWeakEquivalences (rightMappingSpaceMap
      (((pre i).app spaces.{u}) ≫ e.hom) (f x hD) (g x G)) := by
    rw [rightMappingMap_comp]
    refine simplicialGeometricWeakEquivalences.comp_mem _ _ hGeom ?_
    let : IsIso (rightMappingSpaceMap e.hom (((pre i).app spaces.{u}).app (op ⦋0⦌) (f x hD))
        (((pre i).app spaces.{u}).app (op ⦋0⦌) (g x G))) :=
      isIso_rightMappingSpaceMap_of_iso e _ _
    exact MorphismProperty.of_isIso _ _
  exact (congrArg (fun k ↦ simplicialGeometricWeakEquivalences (rightMappingSpaceMap k (f x hD) (g x G))) hEq).mp h₀

end
end HigherToposTheory
