module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.AbsolutePointKan
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst prodComparisonIso prodComparison_fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev O := SSet.opFunctor.{u+1}

private instance : O.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
private instance : PreservesLimits O.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private instance : MonoidalClosedFunctor O.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts O SSet.opEquivalence.toAdjunction

/-- Opposite commutes with the actual absolute function space. -/
def functionSpaceOpIso (B D : SSet.{u+1}) :
    ((ihom B).obj D).op ≅ (ihom B.op).obj D.op :=
  asIso ((expComparison O B).app D)

set_option backward.isDefEq.respectTransparency false in
private theorem functionSpaceOpIso_uncurry {B D T : SSet.{u+1}} (f : T ⟶ (ihom B).obj D) :
    uncurry (O.map f ≫ (functionSpaceOpIso B D).hom) =
      inv (CartesianMonoidalCategory.prodComparison O B T) ≫ O.map (uncurry f) := by
  rw [uncurry_natural_left]
  change B.op ◁ O.map f ≫ uncurry ((expComparison O B).app D) = _
  rw [uncurry_expComparison, ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← Functor.map_comp, ← uncurry_eq]

set_option backward.isDefEq.respectTransparency false in
theorem functionSpaceOpIso_vertex {B D : SSet.{u+1}} (f : B ⟶ D) :
    (functionSpaceOpIso B D).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (functionSpaceVertexEquiv B D f)) =
        functionSpaceVertexEquiv B.op D.op (O.map f) := by
  let v := functionSpaceVertexEquiv B D f
  let q : (Δ[0] : SSet.{u+1}) ⟶ (ihom B).obj D := yonedaEquiv.symm v
  let E := functionSpaceOpIso B D
  let j := stdSimplex.opIso.{u+1} ⦋0⦌
  apply yonedaEquiv.symm.injective
  have hv : yonedaEquiv.symm (opObjEquiv.symm v) = j.inv ≫ O.map q := by
    rw [yonedaEquiv_symm_zero]
    change _ = j.inv ≫ O.map (yonedaEquiv.symm v)
    rw [yonedaEquiv_symm_zero, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have ha : yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      yonedaEquiv.symm (opObjEquiv.symm v) ≫ E.hom := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
  change yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) = _
  rw [ha, hv, Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_left, functionSpaceOpIso_uncurry, uncurry_functionSpaceVertex]
  change B.op ◁ j.inv ≫ inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫ O.map (uncurry q) = _
  have hq : uncurry q = fst B Δ[0] ≫ f := uncurry_functionSpaceVertex f
  have hf : inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫ O.map (fst B Δ[0]) =
      fst B.op (Δ[0] : SSet.{u+1}).op := by
    rw [IsIso.inv_comp_eq]
    exact (CartesianMonoidalCategory.prodComparison_fst O B Δ[0]).symm
  rw [hq, Functor.map_comp, ← Category.assoc (inv (CartesianMonoidalCategory.prodComparison O B Δ[0])),
    hf, CartesianMonoidalCategory.whiskerLeft_fst_assoc, uncurry_functionSpaceVertex]

set_option backward.isDefEq.respectTransparency false in
theorem functionSpaceOpIso_pre {A B D : SSet.{u+1}} (i : A ⟶ B) :
    O.map ((pre i).app D) ≫ (functionSpaceOpIso A D).hom =
      (functionSpaceOpIso B D).hom ≫ (pre (O.map i)).app D.op := by
  exact (congrArg (fun t ↦ t.app D) (expComparison_whiskerLeft O i)).symm

private abbrev RM := @LeanFormalizations.Quasicategories.rightMappingSpace
private abbrev RMMap := @LeanFormalizations.Quasicategories.rightMappingSpaceMap

private theorem geometric_iff_shared_rightMappingSpaceMap {X Y : SSet.{u+1}}
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) ↔
      simplicialGeometricWeakEquivalences (RMMap f x y) := by
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
    (rightMappingSpaceMap f x y) (rightMappingSpaceIso (f.app (op ⦋0⦌) x)
      (f.app (op ⦋0⦌) y)).hom, rightMappingSpaceIso_naturality,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

private abbrev H := toSimplicialGeometricHomotopyCategory.{u+1}

private theorem geometric_of_isIso_H_map {A B : SSet.{u+1}} (f : A ⟶ B)
    [IsIso (H.map f)] : simplicialGeometricWeakEquivalences f := by
  let K := toKanHomotopyCategory.{u+1}
  have hi : simplicialGeometricWeakEquivalences.IsInvertedBy K :=
    fun _ _ g hg ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences g hg
  let L := Localization.lift K hi H
  let e := Localization.fac K hi H
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
  exact (NatIso.isIso_map_iff e f).1 (inferInstanceAs (IsIso (L.map (H.map f))))

set_option backward.isDefEq.respectTransparency false in
/-- Geometric equivalence of the actual right mapping map in the opposite
detects geometric equivalence for the original map with reversed endpoints. -/
theorem geometric_rightMappingSpaceMap_of_op {X Y : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (x y : X _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences (rightMappingSpaceMap (O.map f)
      (opObjEquiv.symm y) (opObjEquiv.symm x))) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  rw [geometric_iff_shared_rightMappingSpaceMap] at h ⊢
  let m := RMMap f x y
  let m' := RMMap (O.map f) (opObjEquiv.symm y) (opObjEquiv.symm x)
  let : IsIso (H.map m') := Localization.inverts H simplicialGeometricWeakEquivalences m' h
  let a := f.app (op ⦋0⦌) x
  let b := f.app (op ⦋0⦌) y
  let Xh := rightMappingSpaceHomotopyIso x y
  let Yh := rightMappingSpaceHomotopyIso a b
  let Xh' := rightMappingSpaceHomotopyIso (opObjEquiv.symm y) (opObjEquiv.symm x)
  let Yh' := rightMappingSpaceHomotopyIso (opObjEquiv.symm b) (opObjEquiv.symm a)
  let g := homotopyHomMap f (x := x) (y := y) rfl rfl
  let g' := homotopyHomMap (O.map f) (x := opObjEquiv.symm y) (y := opObjEquiv.symm x)
    (x' := opObjEquiv.symm b) (y' := opObjEquiv.symm a) rfl rfl
  have h₁ : Xh'.hom ≫ g' = H.map m' ≫ Yh'.hom :=
    (rightMappingSpaceHomotopyIso_naturality (O.map f) (opObjEquiv.symm y) (opObjEquiv.symm x)).symm
  let : IsIso g' := (isIso_comp_left_iff Xh'.hom g').1 <|
    h₁.symm ▸ inferInstanceAs (IsIso (H.map m' ≫ Yh'.hom))
  have h₂ : (geometricHomOppositeIso x y).hom ≫ g = g' ≫ (geometricHomOppositeIso a b).hom :=
    (geometricHomOppositeIso_naturality f x y).symm
  let : IsIso g := (isIso_comp_left_iff (geometricHomOppositeIso x y).hom g).1 <|
    h₂.symm ▸ inferInstanceAs (IsIso (g' ≫ (geometricHomOppositeIso a b).hom))
  have h₃ : H.map m ≫ Yh.hom = Xh.hom ≫ g := rightMappingSpaceHomotopyIso_naturality f x y
  let : IsIso (H.map m) := (isIso_comp_right_iff (H.map m) Yh.hom).1 <|
    h₃.symm ▸ inferInstanceAs (IsIso (Xh.hom ≫ g))
  exact geometric_of_isIso_H_map m


set_option backward.isDefEq.respectTransparency false in
private theorem geometric_rightMappingSpaceMap_iff_iso_square {X Y X' Y' : SSet.{u+1}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (e : X ≅ X') (e' : Y ≅ Y') (h : f ≫ e'.hom = e.hom ≫ g)
    (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) ↔
      simplicialGeometricWeakEquivalences (rightMappingSpaceMap g
        (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y)) := by
  let : IsIso (rightMappingSpaceMap e'.hom (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) :=
    isIso_rightMappingSpaceMap_of_iso e' _ _
  let : IsIso (rightMappingSpaceMap e.hom x y) := isIso_rightMappingSpaceMap_of_iso e _ _
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
    (rightMappingSpaceMap f x y) (rightMappingSpaceMap e'.hom
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)),
    ← rightMappingMap_comp]
  have hh := congrArg (fun k : X ⟶ Y' ↦
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap k x y)) h
  refine hh.to_iff.trans ?_
  rw [rightMappingMap_comp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction into the original one fiber is a geometric weak equivalence on
right mapping spaces into an actual pointwise right Kan extension. -/
theorem geometric_rightMappingSpace_pre_oneFiber {B D : SSet.{u+1}}
    [B.Quasicategory] [D.Quasicategory] (p : B ⟶ Δ[1]) (F G : B ⟶ D)
    (hg : LeftKanExtension.IsLeftKanFromZeroFiber (oppositeIntervalProjection p) (O.map G)) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap
      ((pre (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u+1}) ⟶ Δ[1]))).app D)
      (functionSpaceVertexEquiv B D F) (functionSpaceVertexEquiv B D G)) := by
  let q := oppositeIntervalProjection p
  let A := correspondenceFiber p 1
  let i : A ⟶ B := pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
  let j := LeftKanExtension.zeroFiberInclusion q
  let E := oppositeCorrespondenceFiberIso p 1
  let : B.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let v := functionSpaceVertexEquiv B.op D.op (O.map G)
  let w := functionSpaceVertexEquiv B.op D.op (O.map F)
  have ht : trivialKanFibrations (rightMappingSpaceMap ((pre j).app D.op) v w) :=
    trivialKanFibrations_rightMappingSpace_pre_zeroFiber (O.map G) (O.map F) q hg
  have hGeom : simplicialGeometricWeakEquivalences (rightMappingSpaceMap ((pre j).app D.op) v w) := by
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rwa [SSet.rlp_monomorphisms]
  have hfac : ((pre (O.map i)).app D.op) = ((pre j).app D.op) ≫ ((pre E.hom).app D.op) := by
    rw [← NatTrans.comp_app, ← pre_map]
    exact congrArg (fun k ↦ (pre k).app D.op) (oppositeCorrespondenceFiberIso_hom_fst p 1).symm
  let K : ((ihom (LeftKanExtension.zeroFiber q)).obj D.op) ≅ (ihom A.op).obj D.op :=
    { hom := (pre E.hom).app D.op
      inv := (pre E.inv).app D.op
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, E.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, E.hom_inv_id, pre_id]; rfl }
  have hv : simplicialGeometricWeakEquivalences (rightMappingSpaceMap ((pre (O.map i)).app D.op) v w) := by
    rw [hfac, rightMappingMap_comp]
    refine simplicialGeometricWeakEquivalences.comp_mem _ _ hGeom ?_
    let : IsIso (rightMappingSpaceMap K.hom (((pre j).app D.op).app (op ⦋0⦌) v)
      (((pre j).app D.op).app (op ⦋0⦌) w)) := isIso_rightMappingSpaceMap_of_iso K _ _
    exact MorphismProperty.of_isIso _ _
  apply geometric_rightMappingSpaceMap_of_op
  refine (geometric_rightMappingSpaceMap_iff_iso_square _ _ (functionSpaceOpIso B D)
    (functionSpaceOpIso A D) (functionSpaceOpIso_pre i) _ _).2 ?_
  rw [functionSpaceOpIso_vertex, functionSpaceOpIso_vertex]
  exact hv

end
end HigherToposTheory
