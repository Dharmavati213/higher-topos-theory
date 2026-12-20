module

import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import all HigherToposTheory.Chapter2.OvercategoryRightFibration
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial

import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

public import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEndpoint
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEndpoint
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import all HigherToposTheory.Chapter2.RightMappingSpaces
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import all HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening

import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all LeanFormalizations.Quasicategories.ConeFibersPushouts

/-!
# Equivalence of the original strict Yoneda section comparison

The chosen lift at the strict identity is compared with enriched evaluation in the
same mapping cylinder. The strict point first passes through the opposite coherent
slice and the actual pointed-space classifier. The two resulting joined probes
give the same edge from the one-point space to the original endomorphism space.

This supplies the strict-section comparison associated to
[HTT Proposition 5.1.3.1, printed p. 320](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=338).
The proof uses the existing original-map comparison in the Kan homotopy category.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SimplicialThickening (uliftOrdinalHomIso)
open CategoryTheory.EnrichedOrdinaryCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section
local notation "Q" => rightMappingSingular coherentRealizationObjectsIso

variable {S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B) (s : S _⦋0⦌)

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedHomComparison (i : B ⟶ D) (a : D) :
    coherentFirstFiberMap s (coherentHomUnstraighteningComparison φ i a) ≫
      (coherentUnstraighteningFiberIso (φ ≫ i) a s).hom =
    (coherentUnstraighteningFunctorFiberIso φ ⟨enrichedHomPresheaf i a⟩ s).hom := by
  let F : SimplicialPresheafDiagram B := ⟨enrichedHomPresheaf i a⟩
  let U := (coherentUnstraighteningFunctor φ).obj F
  let m : Over.mk U.hom ⟶ U := Over.homMk (𝟙 _) (Category.id_comp _)
  let j := coherentHomUnstraighteningComparison φ i a
  let g := (coherentUnstraighteningHomEquiv U.hom φ
    (SimplicialPresheaf.Correspondence.inclusion F.presheaf)
    (SimplicialPresheaf.Correspondence.apex F.presheaf)) m
  have hval : (coherentUnstraighteningHomEquiv U.hom φ i a (m ≫ j)).val =
      (relativeEvalMarked U.hom φ i a g).val := by
    rw [show m ≫ j = _ from coherentHomUnstraighteningComparison_probe φ i a U.hom m]
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcomponent :
      SimplicialPresheafDiagram.component
        (((coherentStraighteningAdjunction φ).homEquiv (Over.mk U.hom) F).symm m)
        (coherentUnstraighteningLabel φ s) =
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap
        (coherentUnstraighteningHomEquiv U.hom φ i a (m ≫ j)).val
        (congrArg (fun k : B ⟶ D ↦ k.obj (coherentUnstraighteningLabel φ s))
          (coherentUnstraighteningHomEquiv U.hom φ i a (m ≫ j)).property.1)
        (coherentUnstraighteningHomEquiv U.hom φ i a (m ≫ j)).property.2 := by
    rw [coherentStraighteningAdjunction_homEquiv_symm, coherentStraighteningHomEquiv_mk_component]
    change markedMap_forward U.hom φ (homRep i a) g (coherentUnstraighteningLabel φ s) = _
    have hg : coherentUnstraighteningHomEquiv U.hom φ i a (m ≫ j) =
        relativeEvalMarked U.hom φ i a g := Subtype.ext hval
    rw [hg, relativeEvalMarked_forward]
  have h₁ := coherentFirstFiberComparison_mate U.hom φ s F m
  have h₂ := coherentFirstFiberComparison_specifiedMate U.hom φ s i a (m ≫ j)
  dsimp only at h₂
  rw [← hcomponent, ← h₁] at h₂
  have hid : coherentFirstFiberMap s m ≫ (coherentUnstraighteningFunctorFiberIso φ F s).hom =
      (coherentUnstraighteningFunctorFiberIso φ F s).hom := by
    have h : coherentFirstFiberMap s m = 𝟙 _ := by
      change ((Over.pullback _).map (𝟙 U)).left = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [h, Category.id_comp]
  apply (coherentRightMappingAdjunction.homEquiv _ _).symm.injective
  rw [hid] at h₂
  have hm : m ≫ j = j := Over.OverMorphism.ext (Category.id_comp _)
  rw [hm] at h₂
  exact h₂

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedTransformation {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) :
    coherentFirstFiberMap s ((coherentUnstraighteningFunctor φ).map a) ≫
      (coherentUnstraighteningFunctorFiberIso φ G s).hom =
    (coherentUnstraighteningFunctorFiberIso φ F s).hom ≫
      (Q).map (SimplicialPresheafDiagram.component a (coherentUnstraighteningLabel φ s)) := by
  let U := (coherentUnstraighteningFunctor φ).obj F
  let m : Over.mk U.hom ⟶ U := 𝟙 U
  let j := (coherentUnstraighteningFunctor φ).map a
  have hj : m ≫ j = j := Category.id_comp _
  have h₁ := coherentFirstFiberComparison_mate U.hom φ s F m
  have h₂ := coherentFirstFiberComparison_mate U.hom φ s G (m ≫ j)
  simp only [coherentStraighteningAdjunction_homEquiv_symm] at h₁ h₂
  change _ =
    coherentFirstFiberComparison U.hom φ s ≫
      SimplicialPresheafDiagram.component
        (coherentStraighteningHomEquiv φ (Over.mk U.hom) G (m ≫ coherentUnstraighteningMap φ a))
        (coherentUnstraighteningLabel φ s) at h₂
  rw [coherentStraighteningHomEquiv_naturality_diagram,
    SimplicialPresheafDiagram.component_comp, ← Category.assoc, ← h₁, hj] at h₂
  apply (coherentRightMappingAdjunction.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  have hid : coherentFirstFiberMap s m = 𝟙 _ := by
    change ((Over.pullback _).map (𝟙 U)).left = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hid, Category.id_comp] at h₂
  exact h₂

private theorem firstFiberMap_comp {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coherentFirstFiberMap s (f ≫ g) = coherentFirstFiberMap s f ≫ coherentFirstFiberMap s g := by
  exact congrArg Over.Hom.left (CategoryTheory.Functor.map_comp (Over.pullback (SSet.const s)) f g)

private theorem firstFiberMap_id (X : Over S) :
    coherentFirstFiberMap s (𝟙 X) = 𝟙 _ :=
  congrArg Over.Hom.left (CategoryTheory.Functor.map_id (Over.pullback (SSet.const s)) X)

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedBaseChange {ψ ψ' : coherentRealization.obj S ⟶ B} (h : ψ = ψ') (a : B) :
    coherentFirstFiberMap s (eqToHom (congrArg (fun θ ↦ coherentUnstraightening θ a) h)) ≫
        (coherentUnstraighteningFiberIso ψ' a s).hom =
      (coherentUnstraighteningFiberIso ψ a s).hom ≫
        (Q).map (eqToHom (by rw [h] :
          (coherentUnstraighteningLabel ψ s ⟶[SSet.{u}] a) =
            (coherentUnstraighteningLabel ψ' s ⟶[SSet.{u}] a))) := by
  subst ψ'
  simp only [eqToHom_refl, firstFiberMap_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedRepresentable (a : B) :
    coherentFirstFiberMap s (coherentRepresentableUnstraighteningIso φ a).hom ≫
      (coherentUnstraighteningFiberIso φ a s).hom =
      (coherentUnstraighteningFunctorFiberIso φ (coherentRepresentableDiagram a) s).hom := by
  rw [coherentRepresentableUnstraighteningIso, Iso.trans_hom, eqToIso.hom, firstFiberMap_comp,
    Category.assoc, normalizedBaseChange s (Category.comp_id φ) a]
  change _ ≫ _ ≫ (Q).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  exact (Category.assoc _ _ _).symm.trans
    ((Category.comp_id _).trans (normalizedHomComparison φ s (𝟙 B) a))

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedRepresentable_inv (a : B) :
    coherentFirstFiberMap s (coherentRepresentableUnstraighteningIso φ a).inv ≫
      (coherentUnstraighteningFunctorFiberIso φ (coherentRepresentableDiagram a) s).hom =
      (coherentUnstraighteningFiberIso φ a s).hom := by
  rw [← normalizedRepresentable φ s a, ← Category.assoc, ← firstFiberMap_comp,
    Iso.inv_hom_id, firstFiberMap_id, Category.id_comp]

local notation "L" => SSet.uliftFunctor
local notation "W" => coherentOppositeSpacesPoint

private def classifierCore {S : SSet.{u+1}} {D : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ coherentYonedaLift D) (a : D)
    (h : ∀ b : D, (b ⟶[SSet.{u}] a).KanComplex) :
    coherentUnstraightening φ (coherentYonedaLiftObject a) ≅
      coherentUnstraightening (φ ≫ coherentRepresentableKanLabel a h) W :=
  (coherentRepresentableUnstraighteningIso φ (coherentYonedaLiftObject a)).symm ≪≫
    (coherentUnstraighteningFunctor φ).mapIso (liftedRepresentableDiagramIso a h) ≪≫
    coherentHomUnstraighteningIso φ (coherentRepresentableKanLabel a h) W

set_option backward.isDefEq.respectTransparency false in
private theorem classifierCore_normalized {S : SSet.{u+1}} {D : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ coherentYonedaLift D) (a : D)
    (h : ∀ b : D, (b ⟶[SSet.{u}] a).KanComplex) (s : S _⦋0⦌) :
    coherentFirstFiberMap s (classifierCore φ a h).hom ≫
        (coherentUnstraighteningFiberIso (φ ≫ coherentRepresentableKanLabel a h) W s).hom =
      (coherentUnstraighteningFiberIso φ (coherentYonedaLiftObject a) s).hom ≫
        (Q).map ((L).map (MonoidalClosed.unitNatIso.app
          ((coherentUnstraighteningLabel φ s).down ⟶[SSet.{u}] a)).hom) := by
  simp only [classifierCore, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, firstFiberMap_comp,
    Category.assoc, coherentHomUnstraighteningIso, asIso_hom]
  rw [normalizedHomComparison, normalizedTransformation, ← Category.assoc,
    normalizedRepresentable_inv]
  rfl

private theorem comparison_preserves_mate {F Q' : SSet.{u} ⥤ SSet.{u}}
    (adj : F ⊣ Q') (p : F ⟶ 𝟭 SSet.{u}) {A B P R : SSet.{u}}
    (i : P ≅ Q'.obj A) (j : R ≅ Q'.obj B) (f : P ⟶ R) (m : A ⟶ B)
    (hf : f ≫ j.hom = i.hom ≫ Q'.map m) :
    (projectionMate adj p).app A ≫ i.inv ≫ f =
      m ≫ (projectionMate adj p).app B ≫ j.inv := by
  apply (cancel_mono j.hom).1
  simp only [Category.assoc, hf, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact ((projectionMate adj p).naturality m).symm

set_option backward.isDefEq.respectTransparency false in
private theorem classifierCore_restriction_mate {S : SSet.{u+1}} {D : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ coherentYonedaLift D) (a : D)
    (h : ∀ b : D, (b ⟶[SSet.{u}] a).KanComplex) (s : S _⦋0⦌) :
    (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _ ≫
        (coherentUnstraighteningFiberIso φ (coherentYonedaLiftObject a) s).inv ≫
        coherentFirstFiberMap s (classifierCore φ a h).hom =
      (L).map (MonoidalClosed.unitNatIso.app
        ((coherentUnstraighteningLabel φ s).down ⟶[SSet.{u}] a)).hom ≫
        (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _ ≫
        (coherentUnstraighteningFiberIso (φ ≫ coherentRepresentableKanLabel a h) W s).inv :=
  comparison_preserves_mate coherentRightMappingAdjunction coherentRightMappingProjection _ _ _ _
    (classifierCore_normalized φ a h s)

section

variable {S : SSet.{u+1}}

private theorem pointedRight_projection (b : S ⟶ spaces.{u}.op) :
    (coherentPointedRightUnstraighteningIso b).hom.left ≫
      pullback.fst (SSet.opFunctor.map pointedSpacesProjection) b =
    (coherentRepresentableUnstraighteningIso (coherentOppositeSpacesLabel b) W).hom.left ≫
      pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint W))
        ((coherentRealizationAdjunction.homEquiv S _) (coherentOppositeSpacesLabel b)) ≫
      liftedSliceToOpposite.hom := by
  unfold coherentPointedRightUnstraighteningIso
  simp only [Iso.trans_hom, Over.comp_left, Category.assoc]
  exact congrArg ((coherentRepresentableUnstraighteningIso (coherentOppositeSpacesLabel b) W).hom.left ≫ ·)
    (IsPullback.isoPullback_hom_fst _)

private theorem pointedLabel_eq {D : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ coherentYonedaLift D) (a : D)
    (h : ∀ b : D, (b ⟶[SSet.{u}] a).KanComplex) :
    coherentOppositeSpacesLabel (coherentRepresentableOppositeSpacesDiagram φ a h) =
      φ ≫ coherentRepresentableKanLabel a h := by
  apply (coherentRealizationAdjunction.homEquiv S _).injective
  rw [coherentOppositeSpacesLabel, Equiv.apply_symm_apply]
  change (_ ≫ _ ≫ (simplicialNerveOppositeIso KanCat).inv) ≫
    (simplicialNerveOppositeIso KanCat).hom ≫
    (simplicialNerveEnrichmentULiftIso.{u,u+1} (KanCatᵒᵖ)).inv = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem pointedCancel {φ ψ : coherentRealization.obj S ⟶ coherentOppositeSpaces.{u}}
    (h : φ = ψ) :
    (coherentRepresentableUnstraighteningIso φ W).inv ≫
      eqToHom (congrArg (fun k ↦ coherentRepresentableUnstraightening k W) h) ≫
      (coherentRepresentableUnstraighteningIso ψ W).hom =
      eqToHom (congrArg (fun k ↦ coherentUnstraightening k W) h) := by
  subst ψ
  simp only [eqToHom_refl, Category.id_comp, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
private theorem castUnstraightening_fst {A : SmallSimplicialCategory.{u+1}}
    {φ ψ : coherentRealization.obj S ⟶ A} (h : φ = ψ) (a : A) :
    (eqToHom (congrArg (fun k ↦ coherentUnstraightening k a) h)).left ≫
      pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        ((coherentRealizationAdjunction.homEquiv S A) ψ) =
      pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        ((coherentRealizationAdjunction.homEquiv S A) φ) := by
  subst ψ
  simp only [eqToHom_refl, Over.id_left, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem classifierProjection {D : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ coherentYonedaLift D) (a : D)
    (h : ∀ b : D, (b ⟶[SSet.{u}] a).KanComplex) :
    (coherentRepresentableOppositeSpacesDiagramIso φ a h).hom.left ≫
      pullback.fst (SSet.opFunctor.map pointedSpacesProjection) (coherentRepresentableOppositeSpacesDiagram φ a h) =
    (classifierCore φ a h).hom.left ≫
      pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint W))
        ((coherentRealizationAdjunction.homEquiv S _) (φ ≫ coherentRepresentableKanLabel a h)) ≫
      liftedSliceToOpposite.hom := by
  let b := coherentRepresentableOppositeSpacesDiagram φ a h
  let ψ := φ ≫ coherentRepresentableKanLabel a h
  let e := classifierCore φ a h
  let c := (coherentRepresentableUnstraighteningIso ψ W).inv
  let f := eqToHom (congrArg (fun k ↦ coherentRepresentableUnstraightening k W) (pointedLabel_eq φ a h).symm)
  change ((e.hom ≫ c ≫ f ≫ (coherentPointedRightUnstraighteningIso b).hom).left) ≫ _ = _
  simp only [Over.comp_left, Category.assoc]
  rw [pointedRight_projection b]
  have H : c ≫ f ≫ (coherentRepresentableUnstraighteningIso (coherentOppositeSpacesLabel b) W).hom =
      eqToHom (congrArg (fun k ↦ coherentUnstraightening k W) (pointedLabel_eq φ a h).symm) :=
    pointedCancel (pointedLabel_eq φ a h).symm
  rw [← Category.assoc f.left, ← Category.assoc c.left, ← Over.comp_left, ← Over.comp_left, H]
  rw [reassoc_of% (castUnstraightening_fst (pointedLabel_eq φ a h).symm W)]

end
end
local notation "vtx" => coherentNerveVertexEquiv

private def underIdentity {C : SSet.{u}} (z : C _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) z) :=
  SSet.const (pointUndercategoryIdentity z) ≫ (simplicialUndercategoryIsoShared _).inv

private def overIdentity {C : SSet.{u}} (z : C _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const (X := Δ[0]) z) :=
  SSet.const (pointOvercategoryIdentity z) ≫ (simplicialOvercategoryIsoShared _).inv

set_option backward.isDefEq.respectTransparency false in
private theorem ambientRight_app {K X Y : SSet.{u}} (e : X ≅ Y) (p : K ⟶ X)
    (p' : K ⟶ Y) (h : p ≫ e.hom = p') (d : SimplexCategoryᵒᵖ) (t : (leftJoinExtensions p).obj d) :
    ((ambientOvercategoryIso e p p' h).hom.app d t).right = t.right ≫ e.hom := by
  subst p'
  rw [ambientOvercategoryIso_hom, eqToHom_refl, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pointSliceOppositeIso_identity {C : SSet.{u}} (z : C _⦋0⦌) :
    (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (underIdentity (SSet.opObjEquiv.symm z)) ≫
      (pointSliceOppositeIso z).hom = overIdentity z := by
  simp only [pointSliceOppositeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    overIdentity]
  have h : SSet.opFunctor.map (underIdentity (SSet.opObjEquiv.symm z)) ≫ SSet.opFunctor.map (simplicialUndercategoryIsoShared _).hom =
        SSet.opFunctor.map (SSet.const (X := Δ[0]) (pointUndercategoryIdentity (SSet.opObjEquiv.symm z))) := by
    rw [← Functor.map_comp, underIdentity, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (SSet.opFunctor.map _), h, opFunctor_map_const_vertex]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (SSet.const _), SSet.const_comp, oppositePointUndercategoryIso_app_identity]
  apply (cancel_mono (simplicialOvercategoryIsoShared (SSet.const z)).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [SSet.const_comp]
  apply congrArg SSet.const
  apply Under.UnderMorphism.ext
  rw [ambientRight_app, pointOvercategoryIdentity_right, pointOvercategoryIdentity_right, SSet.const_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem reversePullbackIso_inv_fst {X S T : SSet.{u}} (p : X ⟶ T) (i : S ⟶ T) :
    (reversePullbackIso p i).inv.left ≫ SSet.opFunctor.map (pullback.fst (SSet.opFunctor.map p) (SSet.opFunctor.map i)) =
      pullback.fst p i ≫ (opFunctorCompOpFunctorIso.app X).inv := by
  let U := opFunctorCompOpFunctorIso.{u}
  have h : (reversePullbackIso p i).hom.left ≫ pullback.fst p i =
      SSet.opFunctor.map (pullback.fst (SSet.opFunctor.map p) (SSet.opFunctor.map i)) ≫ (U.app X).hom := by
    unfold reversePullbackIso
    exact IsPullback.isoPullback_hom_fst _
  apply (cancel_mono (U.app X).hom).1
  rw [Category.assoc, ← h]
  have hid : (reversePullbackIso p i).inv.left ≫ (reversePullbackIso p i).hom.left = 𝟙 _ :=
    congrArg Over.Hom.left (reversePullbackIso p i).inv_hom_id
  rw [← Category.assoc, hid, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem modelSliceIso_fst {B : SmallSimplicialCategory.{u}} {S : SSet.{u+1}}
    (i : S ⟶ ((simplicialNerveFunctor).obj (coherentYonedaLift B)).op) (a : B) :
    (modelSliceIso i a).hom.left ≫ pullback.fst
      (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coherentYonedaLiftObject a)))
      ((coherentRealizationAdjunction.homEquiv S.op _) (covariantLabel i)) =
      pullback.fst (SSet.opFunctor.map (simplicialUndercategoryProjection
        (SSet.const (X := Δ[0]) (coherentCovariantYonedaVertex a)))) (SSet.opFunctor.map i) ≫
        (pointSliceOppositeIso ((vtx (coherentYonedaLift B)).symm (coherentYonedaLiftObject a))).hom := by
  unfold modelSliceIso
  exact IsPullback.isoPullback_hom_fst _

private theorem opPoint_map_inverse {X : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ X.op) :
    ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map g) ≫ (opFunctorCompOpFunctorIso.app X).hom =
      SSet.const (SSet.opObjEquiv (SSet.yonedaEquiv g)) := by
  have h : g = SSet.const (SSet.yonedaEquiv g) := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const _).symm
  rw [h, Category.assoc, opFunctor_map_const_vertex]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
  rfl

private def reversePoint {X : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ X.op :=
  (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map g

private theorem reversePoint_comp {X Y : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ X) (f : X ⟶ Y) :
    reversePoint (g ≫ f) = reversePoint g ≫ SSet.opFunctor.map f := by
  unfold reversePoint
  rw [Functor.map_comp, Category.assoc]

private theorem reversePoint_twice {X : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ X) :
    reversePoint (reversePoint g) ≫ (opFunctorCompOpFunctorIso.app X).hom = g := by
  have hg : g = SSet.const (SSet.yonedaEquiv g) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  rw [hg]
  change ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (reversePoint
    (SSet.const (SSet.yonedaEquiv g)))) ≫ _ = _
  rw [opPoint_map_inverse]
  unfold reversePoint
  rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

private theorem reversePoint_cancel_double {X : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ X) :
    reversePoint (g ≫ (opFunctorCompOpFunctorIso.app X).inv) ≫
      (opFunctorCompOpFunctorIso.app X.op).hom = reversePoint g := by
  have hu : SSet.opFunctor.map (opFunctorCompOpFunctorIso.app X).inv ≫
      (opFunctorCompOpFunctorIso.app X.op).hom = 𝟙 _ := by
    apply (cancel_epi (SSet.opFunctor.map (opFunctorCompOpFunctorIso.app X).hom)).1
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    rfl
  rw [reversePoint_comp, Category.assoc, hu]
  exact Category.comp_id _

private theorem unreversePoint_natural {X Y : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ X.op) (f : X ⟶ Y) :
    (reversePoint g ≫ (opFunctorCompOpFunctorIso.app X).hom) ≫ f =
      reversePoint (g ≫ SSet.opFunctor.map f) ≫ (opFunctorCompOpFunctorIso.app Y).hom := by
  have h : (opFunctorCompOpFunctorIso.app X).hom ≫ f =
      SSet.opFunctor.map (SSet.opFunctor.map f) ≫ (opFunctorCompOpFunctorIso.app Y).hom :=
    (opFunctorCompOpFunctorIso.hom.naturality f).symm
  simp only [Category.assoc, reversePoint_comp, h]

private def edgeOfRightPoint {S : SSet.{u}} {x y : S _⦋0⦌}
    (f : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) : (Δ[1] : SSet.{u}) ⟶ S :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ (rightMappingSpaceHomEquiv _ x y f).val

private theorem edgeOfRightPoint_transport {S : SSet.{u}} {x y x' y' : S _⦋0⦌}
    (hx : x = x') (hy : y = y') (f : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) :
    edgeOfRightPoint (f ≫ (eqToHom (by rw [hx, hy]) : rightMappingSpace x y ⟶ rightMappingSpace x' y')) =
      edgeOfRightPoint f := by
  subst x' y'
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem edgeOfRightPoint_map {S T : SSet.{u}} {x y : S _⦋0⦌}
    (f : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) (k : S ⟶ T) :
    edgeOfRightPoint (f ≫ rightMappingSpaceMap k x y) = edgeOfRightPoint f ≫ k := by
  rw [edgeOfRightPoint, edgeOfRightPoint, rightMappingSpaceMap_homEquiv]
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private def markedEdgeOfRightPoint {C : SmallSimplicialCategory.{u}} {X Y : C}
    (f : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace ((vtx C).symm X) ((vtx C).symm Y)) :
    CoherentNerveEdge X Y := by
  let g := f ≫ (rightMappingSpaceIso _ _).hom
  let e := rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv g)
  have hh : edgeOfRightPoint f = SSet.yonedaEquiv.symm e.edge := by
    rw [edgeOfRightPoint, ← rightMappingSpaceIso_probe]
    change _ ≫ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _ g).val = _
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv g,
      rightMappingSpaceHomEquiv_vertex_val, Iso.inv_hom_id_assoc]
  refine ⟨edgeOfRightPoint f, ?_, ?_⟩
  · change (vtx C) (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ edgeOfRightPoint f)) = X
    rw [hh, e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · change (vtx C) (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ edgeOfRightPoint f)) = Y
    rw [hh, e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem canonicalRightEdge {C : SmallSimplicialCategory.{u}} {X Y : C}
    (e : CoherentNerveEdge X Y) :
    edgeOfRightPoint
      ((SSet.const (coherentNerveEdgeEquiv X Y e) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        coherentHomToRightMapping X Y) = e.val := by
  let P := cosimplicialThickening.{u}.obj ⦋1⦌
  let a := coherentIntervalSource.{u}
  let b := coherentIntervalTarget.{u}
  generalize hF : SSet.yonedaEquiv e.val = F
  have ha : F.obj a = X := (congrArg (fun G : P ⟶ C ↦ G.obj a) hF.symm).trans
    ((coherentNerveEdge_source e.val).symm.trans e.property.1)
  have hb : F.obj b = Y := (congrArg (fun G : P ⟶ C ↦ G.obj b) hF.symm).trans
    ((coherentNerveEdge_target e.val).symm.trans e.property.2)
  subst X Y
  let z := SSet.unitHomEquiv _ coherentIntervalPathIso.{u}.hom
  let k : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace ((vtx P).symm a) ((vtx P).symm b) :=
    SSet.const z ≫ coherentHomToRightMapping a b
  have hk : edgeOfRightPoint k = SSet.yonedaEquiv.symm (𝟙 P : P ⟶ P) := by
    let f : CoherentNerveEdge a b :=
      ⟨SSet.yonedaEquiv.symm (𝟙 P : P ⟶ P), by
        rw [coherentNerveEdge_source, coherentNerveEdge_target, Equiv.apply_symm_apply]
        exact ⟨rfl, rfl⟩⟩
    have hsub : Subsingleton ((a ⟶[SSet.{u}] b) _⦋0⦌) :=
      ⟨fun x y ↦ by
        apply ((coherentIntervalPathIso.{u}.app (op ⦋0⦌)).toEquiv.symm).injective
        exact Subsingleton.elim (α := PUnit) _ _
        ⟩
    exact congrArg Subtype.val ((coherentNerveEdgeEquiv a b).injective
      (hsub.elim (coherentNerveEdgeEquiv a b (markedEdgeOfRightPoint k)) (coherentNerveEdgeEquiv a b f)))
  have he : coherentNerveEdgeEquiv (F.obj a) (F.obj b) e = (F.map a b).app (op ⦋0⦌) z := by
    rw [coherentNerveEdgeEquiv_apply]
    generalize_proofs h₀ h₁
    revert h₀ h₁
    rw [hF]
    intro h₀ h₁
    simp only [LeanFormalizations.Quasicategories.RightMappingComparison.homMap, eqToHom_refl, Category.comp_id]
    rfl
  have hj : SSet.yonedaEquiv.symm (𝟙 P : P ⟶ P) ≫ (simplicialNerveFunctor).map F = e.val := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (𝟙 P : P ⟶ P) ≫ F = SSet.yonedaEquiv e.val
    exact (Category.id_comp F).trans hF.symm
  rw [he, ← SSet.const_comp, Category.assoc, ← coherentHomToRightMapping_naturality,
    ← Category.assoc, namedRightMap]
  have hva : ((simplicialNerveFunctor).map F).app (op ⦋0⦌) ((vtx P).symm a) = (vtx C).symm (F.obj a) :=
    nerveMap_vertex_of_object F a
  have hvb : ((simplicialNerveFunctor).map F).app (op ⦋0⦌) ((vtx P).symm b) = (vtx C).symm (F.obj b) :=
    nerveMap_vertex_of_object F b
  change edgeOfRightPoint (k ≫ rightMappingSpaceMap ((simplicialNerveFunctor).map F) _ _ ≫
    eqToHom (congrArg₂ (fun t s : ((simplicialNerveFunctor).obj C) _⦋0⦌ ↦ rightMappingSpace t s) hva hvb)) = _
  rw [← Category.assoc k, edgeOfRightPoint_transport, edgeOfRightPoint_map, hk]
  · exact hj
  · exact hva
  · exact hvb

open scoped CategoryTheory.Prod MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
private theorem overPoint_join {T : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ T)
    (g : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv p Δ[0] g).val =
      (SSet.yonedaEquiv (g ≫ (simplicialOvercategoryIsoShared p).hom)).right := by
  let e := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv (Δ[0] : SSet.{u}) (Under.mk p)
  let f := e.symm (g ≫ (simplicialOvercategoryIsoShared p).hom)
  have he : (simplicialOvercategoryHomEquiv p Δ[0] g).val = f.right :=
    (simplicialOvercategoryIsoShared_homEquiv p g).symm
  have hf := simplicialJoinUnderRight_homEquiv_app_right f (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  rw [Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at hf
  change _ = f.right at hf
  rw [show (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
      (Δ[0] : SSet.{u}) (Under.mk p) f = g ≫ (simplicialOvercategoryIsoShared p).hom from
    Equiv.apply_symm_apply e _] at hf
  exact he.trans (by rw [← hf]; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem overIdentity_join {T : SSet.{u}} (z : T _⦋0⦌) :
    (simplicialOvercategoryHomEquiv (SSet.const z) Δ[0] (overIdentity z)).val = SSet.const z := by
  rw [overPoint_join, overIdentity, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    SSet.yonedaEquiv_const, pointOvercategoryIdentity_right]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeOfRightPoint_fst {T : SSet.{u}} {z w : T _⦋0⦌}
    (g : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace z w) :
    edgeOfRightPoint g = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const w) Δ[0] (g ≫ pullback.fst _ _)).val := by
  rw [edgeOfRightPoint, rightMappingSpaceHomEquiv_val]
  with_unfolding_all rfl

set_option backward.isDefEq.respectTransparency false in
private theorem enrichedIdentity_edge {C : SmallSimplicialCategory.{u}} (a : C) :
    edgeOfRightPoint
      ((SSet.const ((eId SSet.{u} a).app (op ⦋0⦌) PUnit.unit) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        coherentHomToRightMapping a a) = SSet.const ((vtx C).symm a) := by
  let z := (vtx C).symm a
  let F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ C := EnrichedOver.constant SSet.{u}
    (cosimplicialThickening.{u}.obj ⦋1⦌) (show ForgetEnrichment SSet.{u} C from a)
  have hF : SSet.yonedaEquiv (SSet.const (X := Δ[1]) z) = F := by
    change (SimplicialThickening.functor (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp
      SSet.{u} z = F
    rw [← enrichedFunctor_pointThickening_eq_constant (C := ForgetEnrichment SSet.{u} C) z]
    have hz := (vtx C).apply_symm_apply a
    rw [coherentNerveVertexEquiv_eval] at hz
    let G := SimplicialThickening.functor (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap
    let c (b : C) := EnrichedOver.constant SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (show ForgetEnrichment SSet.{u} C from b)
    have hh : G.comp SSet.{u} (c (z.obj ⟨⟨0⟩⟩)) = G.comp SSet.{u} (c a) :=
      congrArg (fun b : C ↦ G.comp SSet.{u} (c b)) hz
    refine hh.trans (EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_))
    simp only [F, EnrichedFunctor.comp_map, c, EnrichedOver.constant, eqToHom_refl, Category.comp_id,
      ← Category.assoc]
    congr 1
  let e : CoherentNerveEdge a a := ⟨SSet.const z, by
    rw [coherentNerveEdge_source, coherentNerveEdge_target, hF]
    exact ⟨rfl, rfl⟩⟩
  have he : coherentNerveEdgeEquiv a a e = (eId SSet.{u} a).app (op ⦋0⦌) PUnit.unit := by
    rw [coherentNerveEdgeEquiv_apply]
    have hm := homMap_congr_functor hF
      ((coherentNerveEdge_source e.val).symm.trans e.property.1)
      ((coherentNerveEdge_target e.val).symm.trans e.property.2)
      (show F.obj coherentIntervalSource = a from rfl) (show F.obj coherentIntervalTarget = a from rfl)
    change RightMappingComparison.homMap (SSet.yonedaEquiv e.val) _ _ = _ at hm
    rw [hm]
    simp only [RightMappingComparison.homMap, eqToHom_refl, Category.comp_id]
    change (eId SSet.{u} a).app (op ⦋0⦌) _ = _
    rfl
  rw [← he, canonicalRightEdge]

variable {B : SmallSimplicialCategory.{u}} {S : SSet.{u+1}}
  (i : S ⟶ ((simplicialNerveFunctor).obj (coherentYonedaLift B)).op) (a : B)
  (s : S _⦋0⦌)
  (hs : i.app (op ⦋0⦌) s = coherentCovariantYonedaVertex a)

private abbrev leftSliceProjection :=
  simplicialUndercategoryProjection
    (SSet.const (X := Δ[0]) (coherentCovariantYonedaVertex a))

private def underIdentityOver : (Δ[0] : SSet.{u+1}) ⟶ pullback (leftSliceProjection a) i :=
  pullback.lift (underIdentity (coherentCovariantYonedaVertex a)) (SSet.const s)
    (by rw [underIdentity, leftSliceProjection, ← simplicialUndercategoryIsoShared_projection,
      Category.assoc, Iso.inv_hom_id_assoc, pointUndercategoryIdentity_comp_projection,
      SSet.const_comp, hs])

private def modelIdentityOver : (Δ[0] : SSet.{u+1}) ⟶ (coherentUnstraightening (covariantLabel i)
    (coherentYonedaLiftObject a)).left :=
  (reversePoint (underIdentityOver i a s hs ≫ (reversePullbackIso (leftSliceProjection a) i).inv.left) ≫
    (opFunctorCompOpFunctorIso.app (pullback (SSet.opFunctor.map (leftSliceProjection a)) (SSet.opFunctor.map i))).hom) ≫
    (modelSliceIso i a).hom.left

set_option backward.isDefEq.respectTransparency false in
private theorem reversedPullbackPoint_fst {X S T : SSet.{u}} (p : X ⟶ T) (i : S ⟶ T)
    (d : (Δ[0] : SSet.{u}) ⟶ pullback p i) :
    (reversePoint (d ≫ (reversePullbackIso p i).inv.left) ≫
        (opFunctorCompOpFunctorIso.app (pullback (SSet.opFunctor.map p) (SSet.opFunctor.map i))).hom) ≫
        pullback.fst (SSet.opFunctor.map p) (SSet.opFunctor.map i) =
      reversePoint (d ≫ pullback.fst p i) := by
  let P := pullback (SSet.opFunctor.map p) (SSet.opFunctor.map i)
  let g : (Δ[0] : SSet.{u}) ⟶ P.op := d ≫ (reversePullbackIso p i).inv.left
  let k : P ⟶ X.op := pullback.fst (SSet.opFunctor.map p) (SSet.opFunctor.map i)
  change (reversePoint g ≫ (opFunctorCompOpFunctorIso.app P).hom) ≫ k = _
  have hk : g ≫ SSet.opFunctor.map k = (d ≫ pullback.fst p i) ≫ (opFunctorCompOpFunctorIso.app X).inv := by
    change (d ≫ (reversePullbackIso p i).inv.left) ≫ SSet.opFunctor.map k = _
    rw [Category.assoc, show (reversePullbackIso p i).inv.left ≫ SSet.opFunctor.map k = _ from
      reversePullbackIso_inv_fst p i, ← Category.assoc]
  exact (unreversePoint_natural g k).trans
    ((congrArg (fun f ↦ reversePoint f ≫ (opFunctorCompOpFunctorIso.app X.op).hom) hk).trans
      (reversePoint_cancel_double (d ≫ pullback.fst p i)))

private theorem underIdentityOver_fst :
    underIdentityOver i a s hs ≫ pullback.fst (leftSliceProjection a) i =
      underIdentity (coherentCovariantYonedaVertex a) :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem modelIdentityOver_fst :
    modelIdentityOver i a s hs ≫ pullback.fst
      (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coherentYonedaLiftObject a)))
      ((coherentRealizationAdjunction.homEquiv S.op _) (covariantLabel i)) =
    overIdentity ((vtx (coherentYonedaLift B)).symm (coherentYonedaLiftObject a)) := by
  let C := (simplicialNerveFunctor).obj (coherentYonedaLift B)
  let z : C _⦋0⦌ := (vtx (coherentYonedaLift B)).symm (coherentYonedaLiftObject a)
  let p := leftSliceProjection a
  let d := underIdentityOver i a s hs
  let U := pullback (SSet.opFunctor.map p) (SSet.opFunctor.map i)
  let l : (Δ[0] : SSet.{u+1}) ⟶ U :=
    reversePoint (d ≫ (reversePullbackIso p i).inv.left) ≫ (opFunctorCompOpFunctorIso.app U).hom
  let k : U ⟶ _ := pullback.fst (SSet.opFunctor.map p) (SSet.opFunctor.map i)
  let t : _ ⟶ _ := (pointSliceOppositeIso z).hom
  let e : U ⟶ _ := (modelSliceIso i a).hom.left
  let q : (coherentUnstraightening (covariantLabel i) (coherentYonedaLiftObject a)).left ⟶ _ :=
    pullback.fst
      (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coherentYonedaLiftObject a)))
      ((coherentRealizationAdjunction.homEquiv S.op _) (covariantLabel i))
  have he : e ≫ q = k ≫ t := modelSliceIso_fst i a
  have hl : l ≫ k = reversePoint (underIdentity (coherentCovariantYonedaVertex a)) :=
    (reversedPullbackPoint_fst p i d).trans (congrArg reversePoint (underIdentityOver_fst i a s hs))
  change (l ≫ e) ≫ q = overIdentity z
  calc
    (l ≫ e) ≫ q = l ≫ (e ≫ q) := Category.assoc _ _ _
    _ = l ≫ (k ≫ t) := congrArg (l ≫ ·) he
    _ = (l ≫ k) ≫ t := (Category.assoc _ _ _).symm
    _ = reversePoint (underIdentity (SSet.opObjEquiv.symm z)) ≫ t := congrArg (· ≫ t) hl
    _ = overIdentity z := pointSliceOppositeIso_identity z

set_option backward.isDefEq.respectTransparency false in
private theorem modelIdentityOver_base :
    modelIdentityOver i a s hs ≫ (coherentUnstraightening
      (covariantLabel i) (coherentYonedaLiftObject a)).hom =
    SSet.const (SSet.opObjEquiv.symm s) := by
  let p := leftSliceProjection a
  let d := underIdentityOver i a s hs
  let e := reversePullbackIso p i
  let k := pullback.snd (SSet.opFunctor.map p) (SSet.opFunctor.map i)
  change ((reversePoint (d ≫ e.inv.left) ≫ (opFunctorCompOpFunctorIso.app _).hom) ≫ _) ≫ _ = _
  rw [Category.assoc, Over.w]
  change (reversePoint (d ≫ e.inv.left) ≫
    (opFunctorCompOpFunctorIso.app (pullback (SSet.opFunctor.map p) (SSet.opFunctor.map i))).hom) ≫ k = _
  have hn : (opFunctorCompOpFunctorIso.app (pullback (SSet.opFunctor.map p) (SSet.opFunctor.map i))).hom ≫ k =
      SSet.opFunctor.map (SSet.opFunctor.map k) ≫ (opFunctorCompOpFunctorIso.app S.op).hom :=
    (opFunctorCompOpFunctorIso.hom.naturality k).symm
  rw [Category.assoc, hn, ← Category.assoc, ← reversePoint_comp]
  have he : e.inv.left ≫ SSet.opFunctor.map k ≫ (opFunctorCompOpFunctorIso.app S).hom = pullback.snd p i := e.inv.w
  have hh : e.inv.left ≫ SSet.opFunctor.map k = pullback.snd p i ≫ (opFunctorCompOpFunctorIso.app S).inv := by
    apply (cancel_mono (opFunctorCompOpFunctorIso.app S).hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using he
  rw [Category.assoc, hh, ← Category.assoc, show d ≫ pullback.snd p i = SSet.const s from pullback.lift_snd _ _ _,
    reversePoint_cancel_double, reversePoint, opFunctor_map_const_vertex]
  rw [Iso.inv_hom_id_assoc]

private def modelIdentityFiber : (Δ[0] : SSet.{u+1}) ⟶ coherentUnstraighteningFiber
    (covariantLabel i) (coherentYonedaLiftObject a) (SSet.opObjEquiv.symm s) :=
  pullback.lift (modelIdentityOver i a s hs) (𝟙 _) (by
    rw [Category.id_comp, modelIdentityOver_base])

private theorem overIdentity_projection {C : SSet.{u}} (z : C _⦋0⦌) :
    overIdentity z ≫ simplicialOvercategoryProjection (SSet.const (X := Δ[0]) z) =
      SSet.const z := by
  rw [overIdentity, ← simplicialOvercategoryIsoShared_projection, Category.assoc, Iso.inv_hom_id_assoc]
  exact pointOvercategoryIdentity_comp_projection z

set_option backward.isDefEq.respectTransparency false in
include hs in
private theorem modelIdentityFiber_label :
    coherentUnstraighteningLabel (covariantLabel i) (SSet.opObjEquiv.symm s) =
      coherentYonedaLiftObject a := by
  let g := (coherentRealizationAdjunction.homEquiv S.op _) (covariantLabel i)
  let p := simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coherentYonedaLiftObject a))
  let F := modelIdentityOver i a s hs
  have hp : (F ≫ pullback.fst p g) ≫ p = coherentUnstraighteningNervePoint (coherentYonedaLiftObject a) :=
    congrArg (· ≫ p) (modelIdentityOver_fst i a s hs) |>.trans (overIdentity_projection _)
  rw [Category.assoc, pullback.condition, ← Category.assoc] at hp
  have hc : F ≫ pullback.snd p g = SSet.const (SSet.opObjEquiv.symm s) := modelIdentityOver_base i a s hs
  rw [hc, coherentTranspose_point] at hp
  have hh := congrArg SSet.yonedaEquiv hp
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hh
  exact (vtx (coherentYonedaLift B)).symm.injective hh

private def enrichedIdentityPoint {C : SmallSimplicialCategory.{u}} (a b : C) (h : b = a) :
    (Δ[0] : SSet.{u}) ⟶ (b ⟶[SSet.{u}] a) := by
  subst b
  exact SSet.const ((eId SSet.{u} a).app (op ⦋0⦌) PUnit.unit)

private theorem enrichedIdentityPoint_edge {C : SmallSimplicialCategory.{u}} (a b : C) (h : b = a) :
    edgeOfRightPoint (enrichedIdentityPoint a b h ≫ coherentHomToRightMapping b a) =
      SSet.const ((vtx C).symm a) := by
  subst b
  exact enrichedIdentity_edge a

set_option backward.isDefEq.respectTransparency false in
private theorem unstraighteningFiberComparison_rightMapping {C : SmallSimplicialCategory.{u}}
    {S : SSet.{u}} (φ : coherentRealization.obj S ⟶ C) (a : C) (s : S _⦋0⦌) :
    coherentUnstraighteningFiberComparison φ a s ≫ (coherentUnstraighteningFiberRightMappingIso φ a s).hom =
      coherentHomToRightMapping (coherentUnstraighteningLabel φ s) a := by
  rw [coherentUnstraighteningFiberComparison, coherentUnstraighteningFiberIso, Iso.trans_inv,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem modelIdentityFiber_normalized :
    modelIdentityFiber i a s hs =
      enrichedIdentityPoint (coherentYonedaLiftObject a) _ (modelIdentityFiber_label i a s hs) ≫
        coherentUnstraighteningFiberComparison (covariantLabel i) (coherentYonedaLiftObject a)
          (SSet.opObjEquiv.symm s) := by
  let φ := covariantLabel i
  let w := coherentYonedaLiftObject a
  let v := SSet.opObjEquiv.symm s
  let e := coherentUnstraighteningFiberRightMappingIso φ w v
  let q := simplicialOvercategoryProjection (coherentUnstraighteningNervePoint w)
  let f := modelIdentityFiber i a s hs
  let b := coherentUnstraighteningLabel φ v
  let g := enrichedIdentityPoint w b (modelIdentityFiber_label i a s hs)
  have h₁ : (f ≫ e.hom) ≫ pullback.fst q (coherentUnstraighteningNervePoint b) =
      overIdentity ((vtx (coherentYonedaLift B)).symm w) := by
    rw [Category.assoc, coherentUnstraighteningFiber_restriction, ← Category.assoc f]
    unfold f modelIdentityFiber
    rw [pullback.lift_fst]
    exact modelIdentityOver_fst i a s hs
  have h₂ : edgeOfRightPoint (f ≫ e.hom) = SSet.const ((vtx (coherentYonedaLift B)).symm w) := by
    rw [edgeOfRightPoint_fst, h₁, overIdentity_join, SSet.comp_const]
  have h₃ : edgeOfRightPoint (g ≫ coherentHomToRightMapping b w) =
      SSet.const ((vtx (coherentYonedaLift B)).symm w) :=
    enrichedIdentityPoint_edge w b _
  have he : Function.Injective (fun k : (Δ[0] : SSet.{u+1}) ⟶ _ ↦ edgeOfRightPoint
      (x := (vtx (coherentYonedaLift B)).symm b) (y := (vtx (coherentYonedaLift B)).symm w) k) := by
    intro k l h
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    exact (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv).1 h
  change f = g ≫ coherentUnstraighteningFiberComparison φ w v
  apply (cancel_mono e.hom).1
  rw [Category.assoc, unstraighteningFiberComparison_rightMapping]
  exact he (h₂.trans h₃.symm)

private theorem reversePoint_unreversePoint {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X.op) :
    reversePoint (reversePoint f ≫ (opFunctorCompOpFunctorIso.app X).hom) = f := by
  have hU : SSet.opFunctor.map (opFunctorCompOpFunctorIso.app X).hom =
      (opFunctorCompOpFunctorIso.app X.op).hom := rfl
  rw [reversePoint_comp, hU, reversePoint_twice]

set_option backward.isDefEq.respectTransparency false in
private theorem reversePullbackIso_hom_fst {X S T : SSet.{u}} (p : X ⟶ T) (i : S ⟶ T) :
    (reversePullbackIso p i).hom.left ≫ pullback.fst p i =
      SSet.opFunctor.map (pullback.fst (SSet.opFunctor.map p) (SSet.opFunctor.map i)) ≫ (opFunctorCompOpFunctorIso.app X).hom := by
  unfold reversePullbackIso
  exact IsPullback.isoPullback_hom_fst _

set_option backward.isDefEq.respectTransparency false in
private theorem reversePullbackIso_cast_hom_fst {X S T : SSet.{u}} (p : X ⟶ T) (i : S ⟶ T)
    (j : S.op ⟶ T.op) (h : SSet.opFunctor.map i = j) :
    ((h ▸ reversePullbackIso p i : reverseSlice (Over.mk (pullback.snd (SSet.opFunctor.map p) j)) ≅
      Over.mk (pullback.snd p i))).hom.left ≫ pullback.fst p i =
      SSet.opFunctor.map (pullback.fst (SSet.opFunctor.map p) j) ≫ (opFunctorCompOpFunctorIso.app X).hom := by
  subst j
  exact reversePullbackIso_hom_fst p i

private theorem reverseCovariantClassifier {B : SmallSimplicialCategory.{u}} {S : SSet.{u+1}}
    (i : S ⟶ ((simplicialNerveFunctor).obj (coherentYonedaLift B)).op) (a : B)
    (h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    (SSet.opFunctor.map (coherentCovariantYonedaDiagram i a h)) =
      coherentRepresentableOppositeSpacesDiagram (covariantLabel i) a h := by
  let : SSet.opFunctor.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact SSet.opFunctor.map_preimage _

include hs in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem coherentCovariantYonedaDiagramIso_identity_projection
    (h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    underIdentityOver i a s hs ≫ (coherentCovariantYonedaDiagramIso i a h).hom.left ≫
      pullback.fst pointedSpacesProjection (coherentCovariantYonedaDiagram i a h) =
    reversePoint (modelIdentityOver i a s hs ≫
      (coherentRepresentableOppositeSpacesDiagramIso (covariantLabel i) a h).hom.left ≫
      pullback.fst (SSet.opFunctor.map pointedSpacesProjection)
        (coherentRepresentableOppositeSpacesDiagram (covariantLabel i) a h)) ≫
      (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex)).hom := by
  let p := leftSliceProjection a
  let d := underIdentityOver i a s hs
  let b := coherentCovariantYonedaDiagram i a h
  let b' := coherentRepresentableOppositeSpacesDiagram (covariantLabel i) a h
  let U := pullback (SSet.opFunctor.map p) (SSet.opFunctor.map i)
  let V := (coherentUnstraightening (covariantLabel i) (coherentYonedaLiftObject a)).left
  let P := simplicialUndercategory onePointSpaceVertex.{u}
  let e := reversePullbackIso p i
  let g : (Δ[0] : SSet.{u+1}) ⟶ U.op := d ≫ e.inv.left
  let k : U ⟶ V := (modelSliceIso i a).hom.left
  let j : V ⟶ (pullback (SSet.opFunctor.map pointedSpacesProjection) b') :=
    (coherentRepresentableOppositeSpacesDiagramIso (covariantLabel i) a h).hom.left
  let π : pullback (SSet.opFunctor.map pointedSpacesProjection) b' ⟶ P.op := pullback.fst (SSet.opFunctor.map pointedSpacesProjection) b'
  have hb : SSet.opFunctor.map b = b' := reverseCovariantClassifier i a h
  let r : reverseSlice (Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b')) ≅
      Over.mk (pullback.snd pointedSpacesProjection b) :=
    hb ▸ reversePullbackIso pointedSpacesProjection b
  have hr : r.hom.left ≫ pullback.fst pointedSpacesProjection b =
      SSet.opFunctor.map π ≫ (opFunctorCompOpFunctorIso.app P).hom :=
    reversePullbackIso_cast_hom_fst pointedSpacesProjection b b' (reverseCovariantClassifier i a h)
  have hh : (coherentCovariantYonedaDiagramIso i a h).hom.left =
      e.inv.left ≫ SSet.opFunctor.map k ≫ SSet.opFunctor.map j ≫ r.hom.left := by
    unfold coherentCovariantYonedaDiagramIso
    simp only [Iso.trans_hom, Iso.symm_hom, Over.comp_left]
    rfl
  have hleft :
      d ≫ (coherentCovariantYonedaDiagramIso i a h).hom.left ≫ pullback.fst pointedSpacesProjection b =
        g ≫ SSet.opFunctor.map (k ≫ j ≫ π) ≫ (opFunctorCompOpFunctorIso.app P).hom := by
    rw [hh]
    simp only [Category.assoc, hr, CategoryTheory.Functor.map_comp]
    rw [← Category.assoc d]
  have hright :
      reversePoint (((reversePoint g ≫ (opFunctorCompOpFunctorIso.app U).hom) ≫ k) ≫ j ≫ π) ≫
          (opFunctorCompOpFunctorIso.app P).hom =
        g ≫ SSet.opFunctor.map (k ≫ j ≫ π) ≫ (opFunctorCompOpFunctorIso.app P).hom := by
    rw [Category.assoc _ k, ← Category.assoc (reversePoint g ≫ _),
      Category.assoc _ k, unreversePoint_natural g (k ≫ j ≫ π),
      reversePoint_unreversePoint]
    exact Category.assoc _ _ _
  exact hleft.trans hright.symm

local notation "W" => coherentOppositeSpacesPoint
private def transportedIdentityUnitPoint {B : SmallSimplicialCategory.{u}} (a : B)
    (b : coherentYonedaLift B) (hb : b = coherentYonedaLiftObject a) :
    (Δ[0] : SSet.{u+1}) ⟶
      (SSet.uliftFunctor.{u+1,u}).obj
        ((ihom (𝟙_ SSet.{u})).obj (b.down ⟶[SSet.{u}] a)) :=
  enrichedIdentityPoint (coherentYonedaLiftObject a) b hb ≫
    SSet.uliftFunctor.map (MonoidalClosed.unitNatIso.app _).hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem modelIdentityOver_classifier_projection
    (h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    modelIdentityOver i a s hs ≫
      (coherentRepresentableOppositeSpacesDiagramIso (covariantLabel i) a h).hom.left ≫
      pullback.fst (SSet.opFunctor.map pointedSpacesProjection)
        (coherentRepresentableOppositeSpacesDiagram (covariantLabel i) a h) =
    (transportedIdentityUnitPoint a _ (modelIdentityFiber_label i a s hs) ≫
      coherentHomToRightMapping
        (coherentUnstraighteningLabel (covariantLabel i ≫ coherentRepresentableKanLabel a h)
          (SSet.opObjEquiv.symm s)) coherentOppositeSpacesPoint) ≫
      pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint W))
        (coherentUnstraighteningNervePoint (coherentUnstraighteningLabel
          (covariantLabel i ≫ coherentRepresentableKanLabel a h) (SSet.opObjEquiv.symm s))) ≫
      liftedSliceToOpposite.hom := by
  let φ := covariantLabel i
  let ψ := φ ≫ coherentRepresentableKanLabel a h
  let w := coherentYonedaLiftObject a
  let v := SSet.opObjEquiv.symm s
  let j := (classifierCore φ a h).hom
  let f := modelIdentityFiber i a s hs
  let u := modelIdentityOver i a s hs
  let b := coherentUnstraighteningLabel ψ v
  let π := simplicialOvercategoryProjection (coherentUnstraighteningNervePoint W)
  let g := enrichedIdentityPoint w (coherentUnstraighteningLabel φ v) (modelIdentityFiber_label i a s hs)
  let m := SSet.uliftFunctor.map (MonoidalClosed.unitNatIso.app
    ((coherentUnstraighteningLabel φ v).down ⟶[SSet.{u}] a)).hom
  have hf : f ≫ pullback.fst (coherentUnstraightening φ w).hom (SSet.const v) = u :=
    pullback.lift_fst _ _ _
  have h₁ : f ≫ coherentFirstFiberMap v j = g ≫ m ≫ coherentUnstraighteningFiberComparison ψ W v := by
    have hg : f = g ≫ coherentUnstraighteningFiberComparison φ w v :=
      modelIdentityFiber_normalized i a s hs
    have hm : coherentUnstraighteningFiberComparison φ w v ≫ coherentFirstFiberMap v j =
        m ≫ coherentUnstraighteningFiberComparison ψ W v := by
      unfold coherentUnstraighteningFiberComparison
      simp only [Category.assoc]
      exact classifierCore_restriction_mate φ a h v
    exact (congrArg (· ≫ coherentFirstFiberMap v j) hg).trans
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hm))
  have h₂ : (f ≫ coherentFirstFiberMap v j) ≫
      pullback.fst (coherentUnstraightening ψ W).hom (SSet.const v) = u ≫ j.left := by
    rw [Category.assoc, firstFiberMap_fst, ← Category.assoc f, hf]
  let E := (coherentUnstraighteningFiberRightMappingIso ψ W v).hom
  let R := pullback.fst π (coherentUnstraighteningNervePoint b)
  let F := pullback.fst (coherentUnstraightening ψ W).hom (SSet.const (X := Δ[0]) v)
  let T := pullback.fst π ((coherentRealizationAdjunction.homEquiv _ _) ψ)
  have h₃ : (g ≫ m) ≫ coherentHomToRightMapping b W ≫ R = (u ≫ j.left) ≫ T := by
    let c := f ≫ coherentFirstFiberMap v j
    have hc : c ≫ E = (g ≫ m) ≫ coherentHomToRightMapping b W :=
      (congrArg (· ≫ E) h₁).trans ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).symm.trans (congrArg ((g ≫ m) ≫ ·)
          (unstraighteningFiberComparison_rightMapping ψ W v))))
    calc
      _ = (c ≫ E) ≫ R := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ R) hc.symm)
      _ = c ≫ (F ≫ T) := (Category.assoc _ _ _).trans
        (congrArg (c ≫ ·) (coherentUnstraighteningFiber_restriction ψ W v))
      _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) h₂)
  rw [classifierProjection φ a h]
  change u ≫ j.left ≫ T ≫ liftedSliceToOpposite.hom =
    ((g ≫ m) ≫ coherentHomToRightMapping b W) ≫ R ≫ liftedSliceToOpposite.hom
  simpa only [Category.assoc] using congrArg (· ≫ liftedSliceToOpposite.hom) h₃.symm

section
private def sliceIdentityOver {S X : SSet.{u}} (i : S ⟶ X) (s : S _⦋0⦌)
    (z : X _⦋0⦌) (hs : i.app (op ⦋0⦌) s = z) :
    (Δ[0] : SSet.{u}) ⟶ pullback (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)) i :=
  pullback.lift (underIdentity z) (SSet.const s) (by
    rw [underIdentity, ← simplicialUndercategoryIsoShared_projection,
      Category.assoc, Iso.inv_hom_id_assoc, pointUndercategoryIdentity_comp_projection,
      SSet.const_comp, hs])

set_option backward.isDefEq.respectTransparency false in
private theorem sliceIdentityOver_classifier_cast {B : SmallSimplicialCategory.{u}} {S : SSet.{u+1}}
    (i : S ⟶ ((simplicialNerveFunctor).obj (coherentYonedaLift B)).op) (a : B)
    (s : S _⦋0⦌) (z : ((simplicialNerveFunctor).obj (coherentYonedaLift B)).op _⦋0⦌)
    (hs : i.app (op ⦋0⦌) s = z) (hz : z = coherentCovariantYonedaVertex a)
    (h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) (b : S ⟶ spaces.{u})
    (hb : b = coherentCovariantYonedaDiagram i a h) :
    sliceIdentityOver i s z hs ≫
      (show Over.mk (pullback.snd (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)) i) ≅
          Over.mk (pullback.snd pointedSpacesProjection b) from
        hz.symm ▸ hb.symm ▸ coherentCovariantYonedaDiagramIso i a h).hom.left ≫
      pullback.fst pointedSpacesProjection b =
    underIdentityOver i a s (hs.trans hz) ≫ (coherentCovariantYonedaDiagramIso i a h).hom.left ≫
      pullback.fst pointedSpacesProjection (coherentCovariantYonedaDiagram i a h) := by
  subst b
  cases hz
  rfl

local notation "present" => printedYonedaPresheafPresentation
local notation "indexPoint" => printedYonedaEvaluationVertex
local notation "obj" => printedYonedaObject

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem literalClassifiedPoint_opposite_projection {A : SSet.{u}} (x : A _⦋0⦌) :
    literalClassifiedPoint x =
      reversePoint (modelIdentityOver (present A) (obj x) (indexPoint x)
        (printedYonedaPresheafPresentation_vertex x) ≫
        (coherentRepresentableOppositeSpacesDiagramIso (covariantLabel (present A)) (obj x)
          (fun b ↦ rsKan A b (obj x))).hom.left ≫
        pullback.fst (SSet.opFunctor.map pointedSpacesProjection)
          (coherentRepresentableOppositeSpacesDiagram (covariantLabel (present A)) (obj x)
            (fun b ↦ rsKan A b (obj x)))) ≫
      (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex.{u})).hom := by
  let i := present A
  let s := indexPoint x
  let a := obj x
  let z := i.app (op ⦋0⦌) s
  let h := fun b ↦ rsKan A b a
  let hs := printedYonedaPresheafPresentation_vertex x
  let b := printedYonedaPresheaf x
  rw [literalClassifiedPoint, ← Category.assoc (printedYonedaStrictIdentity x), printedYonedaStrictToPullback_identity]
  change (sliceIdentityOver i s z rfl ≫ (printedYonedaPresheafPullbackIso x).hom.left) ≫
    pullback.fst pointedSpacesProjection b = _
  rw [Category.assoc]
  exact (sliceIdentityOver_classifier_cast i a s z rfl hs h b (printedYonedaPresheaf_eq x)).trans
    (coherentCovariantYonedaDiagramIso_identity_projection i a s hs h)

end

section
private abbrev joinPointIso := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0

private def classifiedUnderEdge {C : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ C)
    (g : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p) : (Δ[1] : SSet.{u}) ⟶ C :=
  joinPointIso.inv ≫ (simplicialUndercategoryHomEquiv p Δ[0] g).val

set_option backward.isDefEq.respectTransparency false in
private theorem underPointFiberIso_join {C : SSet.{u}} {p : (Δ[0] : SSet.{u}) ⟶ C}
    {z : C _⦋0⦌} (h : p = SSet.const z) (y : C _⦋0⦌)
    (g : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p (SSet.const y)) :
    (leftMappingSpaceHomEquiv Δ[0] z y
      (g ≫ (eqToIso (congrArg (fun k ↦ simplicialUndercategoryFiber k (SSet.const y)) h)).hom ≫
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace z y).hom)).val =
    (simplicialUndercategoryHomEquiv p Δ[0]
      (g ≫ pullback.fst (simplicialUndercategoryProjection p) (SSet.const y))).val := by
  subst p
  rw [eqToIso.hom, eqToHom_refl, Category.id_comp, leftMappingSpaceHomEquiv_standard_val,
    Category.assoc, simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst,
    ← Category.assoc, simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp]
  exact simplicialUndercategoryIsoShared_hom_app_right (SSet.const z) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pointedFiberLeftMappingIso_join_of_point (K : KanCat.{u})
    (g : (Δ[0] : SSet.{u+1}) ⟶ pointedSpaceFiber (spaces.ofKan K)) :
    (leftMappingSpaceHomEquiv Δ[0] (spaces.ofKan onePointSpace) (spaces.ofKan K)
      (g ≫ (pointedFiberLeftMappingIso K).hom)).val =
    (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0]
      (g ≫ pullback.snd (SSet.const (spaces.ofKan K)) pointedSpacesProjection)).val := by
  let σ := pullbackSymmetry (SSet.const (X := Δ[0]) (spaces.ofKan K)) pointedSpacesProjection
  let f := g ≫ σ.hom
  have hf : f ≫ pullback.fst pointedSpacesProjection (SSet.const (X := Δ[0]) (spaces.ofKan K)) =
      g ≫ pullback.snd (SSet.const (X := Δ[0]) (spaces.ofKan K)) pointedSpacesProjection := by
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
  unfold pointedFiberLeftMappingIso
  simp only [Iso.trans_hom]
  rw [← Category.assoc g]
  exact (underPointFiberIso_join (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm _ f).trans
    (congrArg (fun k ↦ (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0] k).val) hf)

set_option backward.isDefEq.respectTransparency false in
private theorem pointedFiber_eq_cylinder_of_edges (K : KanCat.{u})
    (g : (Δ[0] : SSet.{u+1}) ⟶ pointedSpaceFiber (spaces.ofKan K))
    (f : (Δ[0] : SSet.{u+1}) ⟶ rightMappingSpace (spaces.ofKan onePointSpace) (spaces.ofKan K))
    (he : classifiedUnderEdge onePointSpaceVertex
      (g ≫ pullback.snd (SSet.const (spaces.ofKan K)) pointedSpacesProjection) = edgeOfRightPoint f) :
    g ≫ pointedFiberToCylinder K =
      f ≫ rightMappingSpaceCylinderInclusion (spaces.ofKan onePointSpace) (spaces.ofKan K) := by
  let a := spaces.ofKan onePointSpace.{u}
  let b := spaces.ofKan K
  let l := g ≫ (pointedFiberLeftMappingIso K).hom
  have hj : (leftMappingSpaceHomEquiv Δ[0] a b l).val =
      (rightMappingSpaceHomEquiv Δ[0] a b f).val := by
    rw [pointedFiberLeftMappingIso_join_of_point]
    exact (cancel_epi joinPointIso.inv).1 he
  change l ≫ leftMappingSpaceToCylinderFiber a b = f ≫ rightMappingSpaceCylinderInclusion a b
  apply (cylinderMappingFiberHomEquiv a b).injective
  apply Subtype.ext
  rw [leftMappingSpaceToCylinderFiber_computation, rightMappingSpaceCylinderInclusion_computation, hj]
  have c : cylinderToPrefixPointJoin.{u+1} 0 = cylinderToSuffixPointJoin.{u+1} 0 := by
    apply (cancel_mono joinPointIso.hom).1
    rw [cylinderToPrefixPointJoin_zero_comp_std, cylinderToSuffixPointJoin_zero_comp_std]
  rw [c]

private abbrev originalIdentityValue {A : SSet.{u}} (x : A _⦋0⦌) :=
  (printedYonedaEvaluationLabel x).obj (printedYonedaObject x)

private def enrichedIdentityRightPoint {A : SSet.{u}} (x : A _⦋0⦌) :
    (Δ[0] : SSet.{u+1}) ⟶ rightMappingSpace (spaces.ofKan onePointSpace)
      (spaces.ofKan (originalIdentityValue x)) :=
  SSet.const (ULift.up (printedYonedaIdentity x)) ≫
    SSet.uliftFunctor.map (unitNatIso.app (originalIdentityValue x).obj).hom ≫
    spacesInternalHomToRightMapping onePointSpace (originalIdentityValue x)

set_option backward.isDefEq.respectTransparency false in
private theorem printedYonedaLiteralIdentityCylinder_eq_of_edge {A : SSet.{u}} (x : A _⦋0⦌)
    (he : classifiedUnderEdge onePointSpaceVertex (literalClassifiedPoint x) =
      edgeOfRightPoint (enrichedIdentityRightPoint x)) :
    printedYonedaLiteralIdentityCylinder x = printedYonedaEnrichedIdentityCylinder x := by
  let K := originalIdentityValue x
  let g := literalClassifiedSource x
  have hg : g ≫ pullback.snd (SSet.const (spaces.ofKan K)) pointedSpacesProjection =
      literalClassifiedPoint x := pullback.lift_snd _ _ _
  have h := pointedFiber_eq_cylinder_of_edges K g (enrichedIdentityRightPoint x)
    ((congrArg (classifiedUnderEdge onePointSpaceVertex) hg).trans he)
  simpa only [printedYonedaLiteralIdentityCylinder, printedYonedaEnrichedIdentityCylinder,
    liftedSpaceToCylinder, enrichedIdentityRightPoint, Category.assoc] using h

end

section
private abbrev pointKanValue {B : SmallSimplicialCategory.{u}} (a : B)
    (h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) : KanCat.{u} :=
  ((coherentRepresentableKanLabel a h).obj (coherentYonedaLiftObject a)).unop

private def unitValuePoint (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    (Δ[0] : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj ((ihom (𝟙_ SSet.{u})).obj K.obj) :=
  SSet.const (ULift.up z) ≫ SSet.uliftFunctor.map (unitNatIso.app K.obj).hom

private def oppositeCoherentSlicePoint (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    (Δ[0] : SSet.{u+1}) ⟶ simplicialOvercategory (coherentUnstraighteningNervePoint coherentOppositeSpacesPoint.{u}) :=
  (unitValuePoint K z ≫ coherentHomToRightMapping (Opposite.op K : coherentOppositeSpaces)
    coherentOppositeSpacesPoint) ≫ pullback.fst _ _

private def pointedSpacePointFromOpposite (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
  reversePoint (oppositeCoherentSlicePoint K z ≫ liftedSliceToOpposite.hom) ≫
    (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex.{u})).hom

set_option backward.isDefEq.respectTransparency false in
private theorem transportedIdentityUnitPoint_coherentSlice {B : SmallSimplicialCategory.{u}}
    (a : B) (b : coherentYonedaLift B) (hb : b = coherentYonedaLiftObject a)
    (h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    (transportedIdentityUnitPoint a b hb ≫
      coherentHomToRightMapping ((coherentRepresentableKanLabel a h).obj b) coherentOppositeSpacesPoint) ≫
      pullback.fst (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint coherentOppositeSpacesPoint))
        (coherentUnstraighteningNervePoint ((coherentRepresentableKanLabel a h).obj b)) =
    oppositeCoherentSlicePoint (pointKanValue a h) ((eId SSet.{u} a).app (op ⦋0⦌) PUnit.unit) := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem literalClassifiedPoint_computed {A : SSet.{u}} (x : A _⦋0⦌) :
    literalClassifiedPoint x =
      pointedSpacePointFromOpposite (originalIdentityValue x) (printedYonedaIdentity x) := by
  let i := printedYonedaPresheafPresentation A
  let a := printedYonedaObject x
  let s := printedYonedaEvaluationVertex x
  let hs := printedYonedaPresheafPresentation_vertex x
  let h (b : realizationSingularCategory A) := rsKan A b a
  let v := SSet.opObjEquiv.symm s
  let b := coherentUnstraighteningLabel (covariantLabel i) v
  have hh := modelIdentityOver_classifier_projection i a s hs h
  have hw := transportedIdentityUnitPoint_coherentSlice a b (modelIdentityFiber_label i a s hs) h
  have hval : pointKanValue a h = originalIdentityValue x := rfl
  rw [literalClassifiedPoint_opposite_projection x, hh]
  change reversePoint (((transportedIdentityUnitPoint a b (modelIdentityFiber_label i a s hs) ≫
    coherentHomToRightMapping ((coherentRepresentableKanLabel a h).obj b) coherentOppositeSpacesPoint)) ≫
      pullback.fst _ _ ≫ liftedSliceToOpposite.hom) ≫ _ = _
  rw [← Category.assoc _ (pullback.fst _ _) liftedSliceToOpposite.hom, hw]
  rfl

end

section
private def overPointEdge {X : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ X)
    (g : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p) : (Δ[1] : SSet.{u}) ⟶ X :=
  joinPointIso.inv ≫ (simplicialOvercategoryHomEquiv p Δ[0] g).val

private theorem stdEdgeIso_unique (f : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op) [IsIso f] :
    f = (SSet.stdSimplex.opIso ⦋1⦌).inv := by
  let e := SSet.stdSimplex.opIso.{u} ⦋1⦌
  let k := SSet.stdSimplex.preimage (f ≫ e.hom)
  have hk : SSet.stdSimplex.map k = f ≫ e.hom := SSet.stdSimplex.map_preimage _
  let : IsIso (SSet.stdSimplex.map k) := hk.symm ▸ inferInstanceAs (IsIso (f ≫ e.hom))
  let : IsIso k := isIso_of_reflects_iso k SSet.stdSimplex
  have h := SimplexCategory.eq_id_of_isIso k
  apply (cancel_mono e.hom).1
  rw [← hk, h, CategoryTheory.Functor.map_id, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
private theorem reverseJoinStdEdge :
    joinPointIso.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋0⦌).inv ≫ SSet.opFunctor.map joinPointIso.hom =
      (SSet.stdSimplex.opIso ⦋1⦌).inv := by
  let e : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}).op := (SSet.stdSimplex.opIso ⦋0⦌).symm
  let h := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl (Δ[0] : SSet.{u})) e)
  change joinPointIso.inv ≫ h.hom ≫ (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋0⦌).inv ≫ SSet.opFunctor.map joinPointIso.hom = _
  exact stdEdgeIso_unique _

set_option backward.isDefEq.respectTransparency false in
private theorem reverseJoin_edge {X : SSet.{u}} (k : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X) :
    joinPointIso.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋0⦌).inv ≫ SSet.opFunctor.map k =
      opEdgeMap (joinPointIso.inv ≫ k) := by
  calc
    _ = (joinPointIso.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋0⦌).inv ≫ SSet.opFunctor.map joinPointIso.hom) ≫
          SSet.opFunctor.map (joinPointIso.inv ≫ k) := by
      simp only [Category.assoc, ← SSet.opFunctor.map_comp, Iso.hom_inv_id_assoc]
    _ = _ := congrArg (· ≫ SSet.opFunctor.map (joinPointIso.inv ≫ k)) reverseJoinStdEdge

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSpacesSliceOpposite_edge
    (g : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategory onePointSpaceVertex.{u}) :
    overPointEdge RelativeNerve.rightSpacesPoint
      (reversePoint g ≫ RelativeNerve.pointedSpacesSliceOppositeIso.hom) =
      opEdgeMap (classifiedUnderEdge onePointSpaceVertex g) ≫ (simplicialNerveOppositeIso KanCat.{u}).hom := by
  let p := onePointSpaceVertex.{u}
  let t := simplicialUndercategoryIsoShared p
  let e := joinExtensionsOpIso p
  let k := RelativeNerve.oppositePointRestriction.{u}
  let r := leftJoinExtensionsRestrict k (SSet.opFunctor.map p)
  let c := RelativeNerve.pointOvercategoryAmbientIso.{u}
  let q := RelativeNerve.rightSpacesPoint.{u}
  let v := SSet.yonedaEquiv (g ≫ t.hom)
  have hm : RelativeNerve.pointedSpacesSliceOppositeIso.hom ≫ (simplicialOvercategoryIsoShared q).hom =
      SSet.opFunctor.map t.hom ≫ e.hom ≫ r ≫ c.hom := by
    unfold RelativeNerve.pointedSpacesSliceOppositeIso
    simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom]
    change (SSet.opFunctor.map t.hom ≫ e.hom ≫ r ≫ c.hom ≫ (simplicialOvercategoryIsoShared q).inv) ≫
      (simplicialOvercategoryIsoShared q).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hv : reversePoint g ≫ SSet.opFunctor.map t.hom = SSet.const (SSet.opObjEquiv.symm v) := by
    rw [← reversePoint_comp]
    have h : g ≫ t.hom = SSet.const v := SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    rw [h, reversePoint, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  rw [overPointEdge, overPoint_join, Category.assoc, hm, ← Category.assoc (reversePoint g), hv]
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  change joinPointIso.inv ≫ (c.hom.app _ (r.app _ (e.hom.app _ (SSet.opObjEquiv.symm v)))).right = _
  have hr : r = leftJoinExtensionsRestrictTo k (show k ≫ SSet.opFunctor.map p = k ≫ SSet.opFunctor.map p from rfl) := by
    unfold leftJoinExtensionsRestrictTo
    rw [eqToHom_refl, Category.comp_id]
  rw [ambientRight_app, hr, leftJoinExtensionsRestrictTo_app_right, joinExtensionsOpIso_hom_app_right,
    Equiv.apply_symm_apply]
  have hg : v.right = (simplicialUndercategoryHomEquiv p Δ[0] g).val := by
    rw [simplicialUndercategoryHomEquiv_stdSimplex_right]
    change (SSet.yonedaEquiv (g ≫ t.hom)).right = _
    rw [SSet.yonedaEquiv_comp]
    exact simplicialUndercategoryIsoShared_hom_app_right p _ _
  simpa only [classifiedUnderEdge, hg, Category.assoc] using
    congrArg (· ≫ (simplicialNerveOppositeIso KanCat.{u}).hom) (reverseJoin_edge v.right)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointSliceIso_edge
    (g : (Δ[0] : SSet.{u+1}) ⟶ simplicialOvercategory liftedPoint.{u}) :
    overPointEdge RelativeNerve.rightSpacesPoint (g ≫ liftedPointSliceIso.hom) =
      overPointEdge liftedPoint g ≫ liftedNerveIso.hom := by
  let t := simplicialOvercategoryIsoShared liftedPoint.{u}
  let e := ambientOvercategoryIso liftedNerveIso liftedPoint RelativeNerve.rightSpacesPoint
    liftedPoint_to_rightSpacesPoint
  let q := RelativeNerve.rightSpacesPoint.{u}
  have h : liftedPointSliceIso.hom ≫ (simplicialOvercategoryIsoShared q).hom = t.hom ≫ e.hom := by
    unfold liftedPointSliceIso
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    change t.hom ≫ e.hom ≫ (simplicialOvercategoryIsoShared q).inv ≫
      (simplicialOvercategoryIsoShared q).hom = _
    rw [Iso.inv_hom_id, Category.comp_id]
  rw [overPointEdge, overPoint_join, Category.assoc, h, ← Category.assoc g, SSet.yonedaEquiv_comp]
  change joinPointIso.inv ≫ (e.hom.app _ (SSet.yonedaEquiv (g ≫ t.hom))).right = _
  rw [ambientRight_app, ← Category.assoc]
  exact congrArg (· ≫ liftedNerveIso.hom) (by rw [overPointEdge, overPoint_join])

set_option backward.isDefEq.respectTransparency false in
private theorem liftedSliceToOpposite_edge
    (g : (Δ[0] : SSet.{u+1}) ⟶ simplicialOvercategory liftedPoint.{u}) :
    opEdgeMap (classifiedUnderEdge onePointSpaceVertex
      (reversePoint (g ≫ liftedSliceToOpposite.hom) ≫
        (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex.{u})).hom)) ≫
      (simplicialNerveOppositeIso KanCat.{u}).hom =
    overPointEdge liftedPoint g ≫ liftedNerveIso.hom := by
  let p := g ≫ liftedSliceToOpposite.hom
  let r := reversePoint p ≫ (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex.{u})).hom
  have hr : reversePoint r = p := reversePoint_unreversePoint p
  change opEdgeMap (classifiedUnderEdge onePointSpaceVertex r) ≫ _ = _
  rw [← pointedSpacesSliceOpposite_edge, hr]
  change overPointEdge RelativeNerve.rightSpacesPoint (g ≫
    (liftedPointSliceIso ≪≫ RelativeNerve.pointedSpacesSliceOppositeIso.symm).hom ≫
      RelativeNerve.pointedSpacesSliceOppositeIso.hom) = _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact liftedPointSliceIso_edge g

end

section
private abbrev ordinaryIntervalEdge {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
    {a b : C} (f : a ⟶ b) : (Δ[1] : SSet.{u+1}) ⟶ SimplicialNerve C :=
  SSet.yonedaEquiv.symm (ordinaryChainSimplex (ComposableArrows.mk₁ f))

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryIntervalEdge_op {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
    {a b : C} (f : a ⟶ b) :
    opEdgeMap (ordinaryIntervalEdge f) ≫ (simplicialNerveOppositeIso C).hom =
      ordinaryIntervalEdge f.op := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, opEdgeMap, yonedaEquiv_map_op]
  simp only [ordinaryIntervalEdge, Equiv.apply_symm_apply]
  change (NativeCoherentOpposite.revForward ⦋1⦌).comp SSet.{u}
    (enrichedOppositeFunctor (ordinaryChainSimplex (ComposableArrows.mk₁ f))) = _
  rw [RelativeNerve.ordinaryChainSimplex_reverse]
  have h : reverseNerveChain C (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ f.op :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  rw [h]

private def anchoredMap {P : Type u} {D : Type (u+1)}
    [EnrichedCategory SSet.{u+1} P] [EnrichedCategory SSet.{u+1} D]
    (F : EnrichedFunctor SSet.{u+1} P D) {x y : P} {a b : D}
    (hx : F.obj x = a) (hy : F.obj y = b) :
    (x ⟶[SSet.{u+1}] y) ⟶ (a ⟶[SSet.{u+1}] b) :=
  F.map x y ≫ eqToHom (by rw [hx, hy])

private theorem anchoredMap_congr {P : Type u} {D : Type (u+1)}
    [EnrichedCategory SSet.{u+1} P] [EnrichedCategory SSet.{u+1} D]
    {F G : EnrichedFunctor SSet.{u+1} P D} (h : F = G) {x y : P} {a b : D}
    (hx : F.obj x = a) (hy : F.obj y = b) (hx' : G.obj x = a) (hy' : G.obj y = b) :
    anchoredMap F hx hy = anchoredMap G hx' hy' := by
  subst G
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem ordinaryIntervalEdge_lift {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
    {a b : C} (f : a ⟶ b) :
    let D := simplicialEnrichmentULift.{u,u+1} C
    let p : (a ⟶[SSet.{u}] b) _⦋0⦌ := SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)
    ((coherentNerveEdgeEquiv (C := D) a b).symm (ULift.up p)).val ≫
        (simplicialNerveEnrichmentULiftIso.{u,u+1} C).hom = ordinaryIntervalEdge f := by
  let D := simplicialEnrichmentULift.{u,u+1} C
  let p : (a ⟶[SSet.{u}] b) _⦋0⦌ := SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)
  let e := (coherentNerveEdgeEquiv (C := D) a b).symm (ULift.up p)
  let F := SSet.yonedaEquiv e.val
  let G := ordinaryChainSimplex (ComposableArrows.mk₁ f)
  let U := uliftOrdinalEnrichedFunctor.{u,u+1} 1
  let q := coherentIntervalSource.{u}
  let r := coherentIntervalTarget.{u}
  let q' := coherentIntervalSource.{u+1}
  let r' := coherentIntervalTarget.{u+1}
  change e.val ≫ (simplicialNerveEnrichmentULiftIso.{u,u+1} C).hom = ordinaryIntervalEdge f
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change nerveSimplexEquiv C (op ⦋1⦌) F = SSet.yonedaEquiv (ordinaryIntervalEdge f)
  rw [ordinaryIntervalEdge, Equiv.apply_symm_apply]
  let T (k : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) C) :=
    enrichedFunctorTransport (SSet.uliftFunctor.{u+1,u}) k
  apply (enrichedFunctorTransportEquiv (SSet.uliftFunctor.{u+1,u}) fullyFaithfulSSetULift).injective
  have tr : T (nerveSimplexEquiv C (op ⦋1⦌) F) = U.comp SSet.{u+1} F :=
    nerveSimplexEquiv_transport C (op ⦋1⦌) F
  refine tr.trans ?_
  change U.comp SSet.{u+1} F = T G
  have hFa : F.obj q' = a := (coherentNerveEdge_source e.val).symm.trans e.property.1
  have hFb : F.obj r' = b := (coherentNerveEdge_target e.val).symm.trans e.property.2
  let P := TransportEnrichment (SSet.uliftFunctor.{u+1,u}) (SimplicialThickening (ULift.{u} (Fin 2)))
  let x : P := q
  let y : P := r
  let H : EnrichedFunctor SSet.{u+1} P D := U.comp SSet.{u+1} F
  let K : EnrichedFunctor SSet.{u+1} P D := T G
  have hHa : H.obj x = a := hFa
  have hHb : H.obj y = b := hFb
  have hKa : K.obj x = a := rfl
  have hKb : K.obj y = b := rfl
  have hH : anchoredMap H hHa hHb = U.map x y ≫ homMap F hFa hFb :=
    Category.assoc _ _ _
  have hK : anchoredMap K hKa hKb = (SSet.uliftFunctor.{u+1,u}).map (G.map q r) := by
    change (SSet.uliftFunctor.{u+1,u}).map (G.map q r) ≫ eqToHom (by rfl) = _
    rw [eqToHom_refl, Category.comp_id]
  have hsmall : (G.map q r).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ (coherentIntervalPathIso.{u}).hom) = p := by
    rw [ordinaryChainSimplex_map _ _ _ (by decide)]
    rfl
  have hlarge : (homMap F hFa hFb).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ (coherentIntervalPathIso.{u+1}).hom) = ULift.up p := by
    have h := (coherentNerveEdgeEquiv (C := D) a b).apply_symm_apply (ULift.up p)
    rw [coherentNerveEdgeEquiv_apply] at h
    exact h
  have hU : (U.map x y).app (op ⦋0⦌)
      (ULift.up (SSet.unitHomEquiv _ (coherentIntervalPathIso.{u}).hom)) =
      SSet.unitHomEquiv _ (coherentIntervalPathIso.{u+1}).hom := by
    apply ((coherentIntervalPathIso.{u+1}.app (op ⦋0⦌)).toEquiv.symm).injective
    exact Subsingleton.elim (α := PUnit) _ _
  have hxy : anchoredMap H hHa hHb = anchoredMap K hKa hKb := by
    rw [hH, hK]
    apply (cancel_epi (uliftOrdinalHomIso.{u,u+1} 1 0 1).inv).1
    change (uliftOrdinalHomIso.{u,u+1} 1 0 1).inv ≫
      (uliftOrdinalHomIso.{u,u+1} 1 0 1).hom ≫ homMap F hFa hFb = _
    rw [Iso.inv_hom_id_assoc]
    apply (cancel_epi (coherentIntervalPathIso.{u+1}).hom).1
    apply (SSet.unitHomEquiv _).injective
    change (homMap F hFa hFb).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ (coherentIntervalPathIso.{u+1}).hom) =
      (((uliftOrdinalHomIso.{u,u+1} 1 0 1).inv ≫ (SSet.uliftFunctor.{u+1,u}).map (G.map q r)).app (op ⦋0⦌))
        (SSet.unitHomEquiv _ (coherentIntervalPathIso.{u+1}).hom)
    rw [hlarge, ← hU]
    change ULift.up p = ULift.up ((G.map q r).app (op ⦋0⦌)
      ((uliftOrdinalHomIso.{u,u+1} 1 0 1).inv.app (op ⦋0⦌)
        ((uliftOrdinalHomIso.{u,u+1} 1 0 1).hom.app (op ⦋0⦌) (ULift.up
          (SSet.unitHomEquiv _ (coherentIntervalPathIso.{u}).hom)))).down)
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id]
    exact congrArg ULift.up hsmall.symm
  let E : (cosimplicialThickening.{u+1}.obj ⦋1⦌ ⟶ D) ≃ EnrichedFunctor SSet.{u+1} P D :=
    EnrichedFunctor.precompEquiv U (ordinalObjectEquiv.{u,u+1} 1) (fun _ ↦ rfl) (fun x y ↦ by
      change IsIso (uliftOrdinalHomIso.{u,u+1} 1 x.as.down y.as.down).hom
      infer_instance)
  let F' := E.symm K
  have hE : U.comp SSet.{u+1} F' = K := by
    exact (EnrichedFunctor.precompEquiv_apply U _ _ _ F').symm.trans (E.apply_symm_apply K)
  have hF'a : F'.obj q' = a :=
    (congrArg (fun k : EnrichedFunctor SSet.{u+1} P D ↦ k.obj x) hE).trans hKa
  have hF'b : F'.obj r' = b :=
    (congrArg (fun k : EnrichedFunctor SSet.{u+1} P D ↦ k.obj y) hE).trans hKb
  have hF' : U.map x y ≫ homMap F' hF'a hF'b = anchoredMap K hKa hKb := by
    have hx : (U.comp SSet.{u+1} F').obj x = a := hF'a
    have hy : (U.comp SSet.{u+1} F').obj y = b := hF'b
    exact (Category.assoc _ _ _).symm.trans (anchoredMap_congr hE hx hy hKa hKb)
  have hh : homMap F hFa hFb = homMap F' hF'a hF'b :=
    (cancel_epi (uliftOrdinalHomIso.{u,u+1} 1 0 1).hom).1 (hH.symm.trans (hxy.trans hF'.symm))
  have hf : F = F' := by
    let m : MarkedEnrichedFunctor q' r' a b := ⟨F, hFa, hFb⟩
    let m' : MarkedEnrichedFunctor q' r' a b := ⟨F', hF'a, hF'b⟩
    let E' := intervalMarkedShape.{u+1}.functorEquiv (C := D) a b
    have hh' : E' m = E' m' := hh
    have hm : m = m' := E'.injective hh'
    change m.val = m'.val
    exact congrArg Subtype.val hm
  simpa only [hf] using hE

end

section
open EnrichedOrdinaryCategory

private def selectedPointArrow (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    onePointSpace.{u} ⟶ K :=
  (eHomEquiv SSet.{u}).symm <| (SSet.unitHomEquiv _).symm
    ((unitNatIso.app K.obj).hom.app (op ⦋0⦌) z)

private theorem selectedPointArrow_vertex (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (selectedPointArrow K z)) =
      (unitNatIso.app K.obj).hom.app (op ⦋0⦌) z := by
  unfold selectedPointArrow
  rw [Equiv.apply_symm_apply]
  exact (SSet.unitHomEquiv _).apply_symm_apply _

private theorem unitValuePoint_const (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    unitValuePoint K z =
      SSet.const (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (selectedPointArrow K z)))) := by
  unfold unitValuePoint
  have h := SSet.const_comp (X := (Δ[0] : SSet.{u+1}))
    (ULift.up z) (SSet.uliftFunctor.{u+1,u}.map (unitNatIso.app K.obj).hom)
  refine h.trans ?_
  let P := (ihom (𝟙_ SSet.{u})).obj K.obj
  exact congrArg (fun w : P _⦋0⦌ ↦ SSet.const (X := (Δ[0] : SSet.{u+1}))
    (Y := (SSet.uliftFunctor.{u+1,u}).obj P) (ULift.up w)) (selectedPointArrow_vertex K z).symm

private theorem unitValuePoint_const_op (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    unitValuePoint K z =
      SSet.const (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (selectedPointArrow K z).op))) := by
  rw [unitValuePoint_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem edgeOfLiftedOrdinaryRightPoint {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
    {a b : C} (f : a ⟶ b) :
    edgeOfRightPoint
      ((SSet.const (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f))) : (Δ[0] : SSet.{u+1}) ⟶ _) ≫
        coherentHomToRightMapping (C := simplicialEnrichmentULift.{u,u+1} C) a b) ≫
        (simplicialNerveEnrichmentULiftIso.{u,u+1} C).hom = ordinaryIntervalEdge f := by
  let D := simplicialEnrichmentULift.{u,u+1} C
  let v : ((show D from a) ⟶[SSet.{u+1}] (show D from b)) _⦋0⦌ :=
    ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f))
  let e := (coherentNerveEdgeEquiv (C := D) a b).symm v
  have hv : coherentNerveEdgeEquiv (C := D) a b e = v :=
    (coherentNerveEdgeEquiv (C := D) a b).apply_symm_apply v
  have he := canonicalRightEdge e
  rw [hv] at he
  exact (congrArg (· ≫ (simplicialNerveEnrichmentULiftIso.{u,u+1} C).hom) he).trans
    (ordinaryIntervalEdge_lift f)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeCoherentSlicePoint_edge (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    overPointEdge liftedPoint (oppositeCoherentSlicePoint K z) ≫ liftedNerveIso.hom =
      ordinaryIntervalEdge (selectedPointArrow K z).op := by
  let q := unitValuePoint K z ≫ coherentHomToRightMapping (Opposite.op K : coherentOppositeSpaces)
    coherentOppositeSpacesPoint
  change overPointEdge liftedPoint (q ≫ pullback.fst _ _) ≫ liftedNerveIso.hom = _
  have h : overPointEdge liftedPoint (q ≫ pullback.fst _ _) = edgeOfRightPoint q :=
    (edgeOfRightPoint_fst q).symm
  rw [h]
  change edgeOfRightPoint (unitValuePoint K z ≫ _) ≫ liftedNerveIso.hom = _
  rw [unitValuePoint_const_op]
  exact edgeOfLiftedOrdinaryRightPoint (selectedPointArrow K z).op

set_option backward.isDefEq.respectTransparency false in
private theorem originalRightSpacePoint_edge (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    edgeOfRightPoint (unitValuePoint K z ≫ spacesInternalHomToRightMapping onePointSpace K) =
      ordinaryIntervalEdge (selectedPointArrow K z) := by
  let D := simplicialEnrichmentULift.{u, u+1} KanCat.{u}
  let f := (simplicialNerveEnrichmentULiftIso.{u, u+1} KanCat.{u}).hom
  let a := (coherentNerveVertexEquiv D).symm onePointSpace
  let b := (coherentNerveVertexEquiv D).symm K
  have ha : f.app (op ⦋0⦌) a = spaces.ofKan onePointSpace :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat onePointSpace
  have hb : f.app (op ⦋0⦌) b = spaces.ofKan K :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat K
  have h :
      coherentHomToRightMapping (C := D) onePointSpace K ≫ rightMappingSpaceMap f a b ≫
        eqToHom (by rw [ha, hb]) = spacesInternalHomToRightMapping onePointSpace K := by
    apply (cancel_mono (spacesRightMappingIso onePointSpace K).hom).1
    have hm := simplicialNerveRightMappingULiftIso_comp.{u, u + 1} KanCat onePointSpace K
    change rightMappingSpaceMap f a b ≫ eqToHom (by rw [ha, hb]) ≫
      (spacesRightMappingIso onePointSpace K).hom =
        (coherentNerveRightMappingIsoOfObjects (C := D) onePointSpace K).hom at hm
    rw [coherentHomToRightMapping, spacesInternalHomToRightMapping]
    simp only [Category.assoc, hm, Iso.inv_hom_id, Category.comp_id]
    with_unfolding_all rfl
  rw [← h, ← Category.assoc, ← Category.assoc, edgeOfRightPoint_transport ha hb, edgeOfRightPoint_map,
    unitValuePoint_const]
  exact edgeOfLiftedOrdinaryRightPoint (selectedPointArrow K z)

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSpacePointFromOpposite_edge (K : KanCat.{u}) (z : K.obj _⦋0⦌) :
    classifiedUnderEdge onePointSpaceVertex (pointedSpacePointFromOpposite K z) =
      edgeOfRightPoint (unitValuePoint K z ≫ spacesInternalHomToRightMapping onePointSpace K) := by
  rw [originalRightSpacePoint_edge]
  let f := selectedPointArrow K z
  let g := classifiedUnderEdge onePointSpaceVertex (pointedSpacePointFromOpposite K z)
  have h : opEdgeMap g ≫ (simplicialNerveOppositeIso KanCat.{u}).hom = ordinaryIntervalEdge f.op :=
    (liftedSliceToOpposite_edge (oppositeCoherentSlicePoint K z)).trans (oppositeCoherentSlicePoint_edge K z)
  have eq : opEdgeMap g = opEdgeMap (ordinaryIntervalEdge f) :=
    (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1 (h.trans (ordinaryIntervalEdge_op f).symm)
  have hf := congrArg (fun e ↦ opEdgeMap e ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom) eq
  exact (opEdgeMap_opEdgeMap_hom g).symm.trans (hf.trans (opEdgeMap_opEdgeMap_hom _))

set_option backward.isDefEq.respectTransparency false in
/-- The literal strict identity and the enriched identity define the same point of the
common pointed cylinder. The calculation uses the original classifier and its slice maps. -/
public theorem printedYonedaLiteralIdentityCylinder_eq {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaLiteralIdentityCylinder x = printedYonedaEnrichedIdentityCylinder x := by
  apply printedYonedaLiteralIdentityCylinder_eq_of_edge x
  rw [literalClassifiedPoint_computed]
  exact pointedSpacePointFromOpposite_edge (originalIdentityValue x) (printedYonedaIdentity x)

/-- Evaluating the original chosen lift at the strict identity gives the comparison
through the common enriched cylinder in the Kan homotopy category. -/
public theorem printedYonedaRightMappingToSections_value_comparison {A : SSet.{u}} (x y : A _⦋0⦌) :
    toKanHomotopyCategory.map
      (rightMappingSpaceMap (printedYonedaEmbedding A) (ULift.up x) (ULift.up y) ≫
        printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y) =
      printedYonedaOriginalRightMappingValueComparison x y := by
  apply printedYonedaRightMappingToSections_value_comparison_of_identity x y
  rw [printedYonedaLiteralIdentityCylinder_eq x]
  exact SSet.RelativeMorphism.Homotopy.refl _

/-- For an arbitrary original quasicategory the chosen section comparison is
a geometric weak equivalence. -/
public theorem printedYonedaRightMappingToSections_geometric {A : SSet.{u}} [A.Quasicategory]
    (x y : A _⦋0⦌) :
    simplicialGeometricWeakEquivalences (printedYonedaRightMappingToSections x y) := by
  apply printedYonedaRightMappingToSections_geometric_of_literalIdentity x y
  rw [printedYonedaLiteralIdentityCylinder_eq x]
  exact SSet.RelativeMorphism.Homotopy.refl _

end

end

end HigherToposTheory
