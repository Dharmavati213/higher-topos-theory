module

public import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import all HigherToposTheory.Chapter2.CoherentNerveRightMapping
public import HigherToposTheory.Chapter2.SimplicialWalkingArrow

import LeanFormalizations.Quasicategories.RightMappingTranspose

/-!
# Straightening over a point

The actual coherent Hom from the collapsed base to the cone point represents
Q-realization, as in [HTT, printed p. 76](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=94).
The comparison is the original marked right mapping comparison.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingComparison rightMappingRealization
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "v" =>
  (coherentRealizationObjectsIso : coherentRealization ⋙ objects ≅ vertices)
local notation "vertexOf" => vertex coherentRealization v
local notation "adj" => coherentRealizationAdjunction
local notation "N" => simplicialNerveFunctor
local notation "R" => coherentRealization

/-- The source mark of the point-base cone, coming from the collapsed base. -/
abbrev pointBaseSource (X : SSet.{u}) : (rightMappingCone X) _⦋0⦌ :=
  SSet.yonedaEquiv (rightMappingConeSource X)

/-- The target mark of the point-base cone, coming from the appended vertex. -/
abbrev pointBaseTarget (X : SSet.{u}) : (rightMappingCone X) _⦋0⦌ :=
  SSet.yonedaEquiv (rightMappingConeTarget X)

/-- The actual point-base straightening value, with the original two marks. -/
abbrev pointBaseStraightening (X : SSet.{u}) : SSet.{u} :=
  realizedHom coherentRealization v (pointBaseSource X) (pointBaseTarget X)

private theorem constant_yonedaEquiv {X : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.const (SSet.yonedaEquiv a) = a := by
  apply SSet.yonedaEquiv.injective
  exact SSet.yonedaEquiv_const _

/-- Each simplex gives the corresponding marked simplex of the point-base cone. -/
def pointBaseRightMappingInclusion (X : SSet.{u}) :
    X ⟶ LeanFormalizations.Quasicategories.rightMappingSpace (pointBaseSource X) (pointBaseTarget X) :=
  (rightMappingSpaceConeEquiv X (pointBaseSource X) (pointBaseTarget X)).symm
    ⟨𝟙 _, (Category.comp_id _).trans (constant_yonedaEquiv _).symm,
      (Category.comp_id _).trans (constant_yonedaEquiv _).symm⟩

private theorem pointBaseRightMappingInclusion_markedCone (X : SSet.{u}) :
    (rightMappingSpaceConeEquiv X (pointBaseSource X) (pointBaseTarget X)
      (pointBaseRightMappingInclusion X)).val = 𝟙 _ := by
  simp [pointBaseRightMappingInclusion]

/-- The original Q-realized probe followed by the actual marked Hom map. -/
@[expose]
def pointBaseStraighteningComparison (X : SSet.{u}) :
    rightMappingRealization.obj X ⟶ pointBaseStraightening X :=
  rightMappingRealization.map (pointBaseRightMappingInclusion X) ≫
    LeanFormalizations.Quasicategories.rightMappingComparison coherentRealization v (pointBaseSource X) (pointBaseTarget X)

private def markedConeAdjunction (X : SSet.{u}) {C : SmallSimplicialCategory.{u}}
    (x y : ((N).obj C) _⦋0⦌) :
    { g : rightMappingCone X ⟶ (N).obj C // rightMappingConeSource X ≫ g = SSet.const x ∧
      rightMappingConeTarget X ≫ g = SSet.const y } ≃
    MarkedEnrichedFunctor (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X))
      (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y) := by
  refine (coherentRealizationAdjunction.homEquiv (rightMappingCone X) C).symm.subtypeEquiv ?_
  intro g
  have mark (p : (Δ[0] : SSet.{u}) ⟶ rightMappingCone X) (a : ((N).obj C) _⦋0⦌) :
      p ≫ g = SSet.const a ↔
        (((adj).homEquiv (rightMappingCone X) C).symm g).obj (vertexOf (SSet.yonedaEquiv p)) =
          coherentNerveVertexEquiv C a := by
    have ev : (((adj).homEquiv (rightMappingCone X) C).symm g).obj (vertexOf (SSet.yonedaEquiv p)) =
        coherentNerveVertexEquiv C (SSet.yonedaEquiv (p ≫ g)) := by
      exact (rightMappingAdjoint_vertex v adj g (SSet.yonedaEquiv_comp p g).symm).trans
        (coherentNerveVertexEquiv_apply (SSet.yonedaEquiv (p ≫ g))).symm
    rw [ev, (coherentNerveVertexEquiv C).injective.eq_iff]
    constructor
    · intro e
      rw [e, SSet.yonedaEquiv_const]
    · intro e
      apply SSet.yonedaEquiv.injective
      rwa [SSet.yonedaEquiv_const]
  exact and_congr (mark (rightMappingConeSource X) x) (mark (rightMappingConeTarget X) y)

private abbrev counitMarkedMap {C : SmallSimplicialCategory.{u}}
    (x y : ((N).obj C) _⦋0⦌) :=
  homMap ((adj).counit.app C) (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm

private def pointBaseNerveRightMappingIso {C : SmallSimplicialCategory.{u}}
    (x y : ((N).obj C) _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpace x y ≅ (rightMappingSingular v).obj
      (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) :=
  (rightMappingSpaceIso x y).symm ≪≫ coherentNerveRightMappingIso x y

private theorem pointBaseNerveRightMappingIso_hom {C : SmallSimplicialCategory.{u}}
    (x y : ((N).obj C) _⦋0⦌) :
    (pointBaseNerveRightMappingIso x y).hom = coherentRightMappingAdjunction.homEquiv _ _
      (LeanFormalizations.Quasicategories.rightMappingComparison (R) v x y ≫
        counitMarkedMap x y) := by
  change (rightMappingSpaceIso x y).inv ≫ (coherentNerveRightMappingIso x y).hom = _
  rw [coherentNerveRightMappingIso_hom, ← Adjunction.homEquiv_naturality_left,
    coherentNerveRightMappingComposite_eq_homMap, rightMappingComparison_eq_shared,
    ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

private def pointBaseMarkedFunctorEquivAtVertices (X : SSet.{u}) {C : SmallSimplicialCategory.{u}}
    (x y : ((N).obj C) _⦋0⦌) :
    MarkedEnrichedFunctor (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X))
      (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y) ≃
    (rightMappingRealization.obj X ⟶ (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y)) :=
  (markedConeAdjunction X x y).symm.trans ((rightMappingSpaceConeEquiv X x y).symm.trans
    ((Iso.homCongr (Iso.refl X) (pointBaseNerveRightMappingIso x y)).trans
      (coherentRightMappingAdjunction.homEquiv X _).symm))

private theorem pointBaseMarkedFunctorEquivAtVertices_apply (X : SSet.{u})
    {C : SmallSimplicialCategory.{u}} (x y : ((N).obj C) _⦋0⦌)
    (F : MarkedEnrichedFunctor (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X))
      (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y)) :
    pointBaseMarkedFunctorEquivAtVertices X x y F =
      rightMappingRealization.map
        ((rightMappingSpaceConeEquiv X x y).symm ((markedConeAdjunction X x y).symm F)) ≫
      LeanFormalizations.Quasicategories.rightMappingComparison (R) v x y ≫
      counitMarkedMap x y := by
  change (coherentRightMappingAdjunction.homEquiv X _).symm
    ((𝟙 X) ≫ (rightMappingSpaceConeEquiv X x y).symm ((markedConeAdjunction X x y).symm F) ≫
      (pointBaseNerveRightMappingIso x y).hom) = _
  rw [Category.id_comp, Adjunction.homEquiv_naturality_left_symm, pointBaseNerveRightMappingIso_hom,
    Equiv.symm_apply_apply]

private theorem coneLeg_eq_const {P Y : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ P) (g : P ⟶ Y)
    {x : Y _⦋0⦌} (h : g.app (op ⦋0⦌) (SSet.yonedaEquiv p) = x) : p ≫ g = SSet.const x := by
  apply SSet.yonedaEquiv.injective
  rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- Postcomposition of the original point-base comparison is the Q-realized
marked probe of the resulting simplicial map. -/
theorem pointBaseComparison_post {X Z : SSet.{u}} (g : rightMappingCone X ⟶ Z)
    {x y : Z _⦋0⦌} (hx : g.app (op ⦋0⦌) (pointBaseSource X) = x)
    (hy : g.app (op ⦋0⦌) (pointBaseTarget X) = y) :
    rightMappingRealization.map ((rightMappingSpaceConeEquiv X x y).symm
        ⟨g, by
          apply SSet.yonedaEquiv.injective
          rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const], by
          apply SSet.yonedaEquiv.injective
          rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]⟩) ≫
      LeanFormalizations.Quasicategories.rightMappingComparison (R) v x y =
    pointBaseStraighteningComparison X ≫ realizedHomMap (R) v g hx hy := by
  subst x y
  let a := pointBaseSource X
  let b := pointBaseTarget X
  let s := g.app (op ⦋0⦌) a
  let t := g.app (op ⦋0⦌) b
  let m := pointBaseRightMappingInclusion X
  let m' := (rightMappingSpaceConeEquiv X s t).symm
    ⟨g, coneLeg_eq_const _ g rfl, coneLeg_eq_const _ g rfl⟩
  have hm : m' = m ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap g a b := by
    apply (rightMappingSpaceConeEquiv X s t).injective
    apply Subtype.ext
    change ((rightMappingSpaceConeEquiv X s t) ((rightMappingSpaceConeEquiv X s t).symm _)).val = _
    rw [Equiv.apply_symm_apply, rightMappingSpaceConeEquiv_post,
      pointBaseRightMappingInclusion_markedCone, Category.id_comp]
  change rightMappingRealization.map m' ≫
    LeanFormalizations.Quasicategories.rightMappingComparison (R) v s t = _
  rw [hm, CategoryTheory.Functor.map_comp, Category.assoc]
  exact (congrArg (rightMappingRealization.map m ≫ ·)
    (LeanFormalizations.Quasicategories.rightMappingComparison_naturality (R) v g a b)).trans
      (Category.assoc _ _ _).symm

private theorem pointBaseComparison_counit {X : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    (g : rightMappingCone X ⟶ (N).obj C) {x y : ((N).obj C) _⦋0⦌}
    (hx : g.app (op ⦋0⦌) (pointBaseSource X) = x) (hy : g.app (op ⦋0⦌) (pointBaseTarget X) = y) :
    rightMappingRealization.map ((rightMappingSpaceConeEquiv X x y).symm
        ⟨g, coneLeg_eq_const _ g hx, coneLeg_eq_const _ g hy⟩) ≫
      LeanFormalizations.Quasicategories.rightMappingComparison (R) v x y ≫ counitMarkedMap x y =
    pointBaseStraighteningComparison X ≫ homMap (((adj).homEquiv (rightMappingCone X) C).symm g)
      ((rightMappingAdjoint_vertex v adj g hx).trans (coherentNerveVertexEquiv_apply x).symm)
      ((rightMappingAdjoint_vertex v adj g hy).trans (coherentNerveVertexEquiv_apply y).symm) := by
  have hcomp : realizedHomMap (R) v g (x := pointBaseSource X) (y := pointBaseTarget X) hx hy ≫
      counitMarkedMap x y = homMap (((adj).homEquiv (rightMappingCone X) C).symm g)
        ((rightMappingAdjoint_vertex v adj g hx).trans (coherentNerveVertexEquiv_apply x).symm)
        ((rightMappingAdjoint_vertex v adj g hy).trans (coherentNerveVertexEquiv_apply y).symm) :=
    homMap_comp ((adj).homEquiv_symm_apply (rightMappingCone X) C g).symm _ _ _ _ _ _
  rw [← Category.assoc, pointBaseComparison_post g hx hy, Category.assoc, hcomp]

private theorem pointBaseMarkedFunctorEquivAtVertices_hom (X : SSet.{u})
    {C : SmallSimplicialCategory.{u}} (x y : ((N).obj C) _⦋0⦌)
    (F : MarkedEnrichedFunctor (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X))
      (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y)) :
    pointBaseMarkedFunctorEquivAtVertices X x y F =
      pointBaseStraighteningComparison X ≫ homMap F.val F.property.1 F.property.2 := by
  let G := (markedConeAdjunction X x y).symm F
  let g := G.val
  have hx : g.app (op ⦋0⦌) (pointBaseSource X) = x := by
    change g.app (op ⦋0⦌) (SSet.yonedaEquiv (rightMappingConeSource X)) = x
    rw [← SSet.yonedaEquiv_comp, G.property.1, SSet.yonedaEquiv_const]
  have hy : g.app (op ⦋0⦌) (pointBaseTarget X) = y := by
    change g.app (op ⦋0⦌) (SSet.yonedaEquiv (rightMappingConeTarget X)) = y
    rw [← SSet.yonedaEquiv_comp, G.property.2, SSet.yonedaEquiv_const]
  have hF : (⟨((adj).homEquiv (rightMappingCone X) C).symm g,
      (rightMappingAdjoint_vertex v adj g hx).trans (coherentNerveVertexEquiv_apply x).symm,
      (rightMappingAdjoint_vertex v adj g hy).trans (coherentNerveVertexEquiv_apply y).symm⟩ :
        MarkedEnrichedFunctor (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X))
          (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y)) = F :=
    (markedConeAdjunction X x y).apply_symm_apply F
  rw [pointBaseMarkedFunctorEquivAtVertices_apply]
  exact (pointBaseComparison_counit g hx hy).trans
    (congrArg (fun F => pointBaseStraighteningComparison X ≫ homMap F.val F.property.1 F.property.2) hF)

/-- A functor from the actual coherent point-base cone with prescribed
object images is determined by its original Q-realized marked Hom map. -/
@[expose]
def pointBaseMarkedFunctorEquiv (X : SSet.{u}) {C : SmallSimplicialCategory.{u}} (x y : C) :
    MarkedEnrichedFunctor (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X)) x y ≃
      (rightMappingRealization.obj X ⟶ (x ⟶[SSet.{u}] y)) :=
  Equiv.ofBijective (fun F => pointBaseStraighteningComparison X ≫ homMap F.val F.property.1 F.property.2) (by
    obtain ⟨a, rfl⟩ := (coherentNerveVertexEquiv C).surjective x
    obtain ⟨b, rfl⟩ := (coherentNerveVertexEquiv C).surjective y
    have e := funext (pointBaseMarkedFunctorEquivAtVertices_hom X a b)
    rw [← e]
    exact (pointBaseMarkedFunctorEquivAtVertices X a b).bijective)

/-- Evaluate the classification on the original marked Hom map. -/
theorem pointBaseMarkedFunctorEquiv_apply (X : SSet.{u}) {C : SmallSimplicialCategory.{u}} (x y : C)
    (F : MarkedEnrichedFunctor (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X)) x y) :
    pointBaseMarkedFunctorEquiv X x y F = pointBaseStraighteningComparison X ≫ homMap F.val F.property.1 F.property.2 :=
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The Q-adjunct of a strict right mapping probe is the actual point-base comparison
followed by the enriched Hom map of the transposed collapsed-cone probe. -/
theorem pointBaseStrictProbeAdjunct (X : SSet.{u}) {C : SmallSimplicialCategory.{u}} (a b : C)
    (m : X ⟶ HigherToposTheory.rightMappingSpace ((coherentNerveVertexEquiv C).symm a)
      ((coherentNerveVertexEquiv C).symm b))
    (g : coherentRealization.obj (rightMappingCone X) ⟶ C)
    (hg : (coherentRealizationAdjunction.homEquiv _ C).symm
      (rightMappingSpaceConeEquiv X ((coherentNerveVertexEquiv C).symm a)
        ((coherentNerveVertexEquiv C).symm b)
        (m ≫ (rightMappingSpaceIso ((coherentNerveVertexEquiv C).symm a)
          ((coherentNerveVertexEquiv C).symm b)).hom)).val = g)
    (ha : g.obj (vertexOf (pointBaseSource X)) = a) (hb : g.obj (vertexOf (pointBaseTarget X)) = b) :
    (coherentRightMappingAdjunction.homEquiv X (a ⟶[SSet.{u}] b)).symm
        (m ≫ (coherentNerveRightMappingIsoOfObjects a b).hom) =
      pointBaseStraighteningComparison X ≫ homMap g ha hb := by
  let E := coherentNerveVertexEquiv C
  let x := E.symm a
  let y := E.symm b
  let n := m ≫ (rightMappingSpaceIso x y).hom
  let q := rightMappingSpaceConeEquiv X x y n
  let F := markedConeAdjunction X x y q
  have hF := pointBaseMarkedFunctorEquivAtVertices_hom X x y F
  change (coherentRightMappingAdjunction.homEquiv X (E x ⟶[SSet.{u}] E y)).symm
    (𝟙 X ≫ (rightMappingSpaceConeEquiv X x y).symm ((markedConeAdjunction X x y).symm F) ≫
      (pointBaseNerveRightMappingIso x y).hom) =
      pointBaseStraighteningComparison X ≫ homMap F.val F.property.1 F.property.2 at hF
  rw [Category.id_comp, Equiv.symm_apply_apply] at hF
  change (coherentRightMappingAdjunction.homEquiv X (E x ⟶[SSet.{u}] E y)).symm
    ((rightMappingSpaceConeEquiv X x y).symm ((rightMappingSpaceConeEquiv X x y) n) ≫
      (pointBaseNerveRightMappingIso x y).hom) = _ at hF
  rw [Equiv.symm_apply_apply] at hF
  have hm : n ≫ (pointBaseNerveRightMappingIso x y).hom = m ≫ (coherentNerveRightMappingIso x y).hom := by
    change (m ≫ (rightMappingSpaceIso x y).hom) ≫
      (rightMappingSpaceIso x y).inv ≫ (coherentNerveRightMappingIso x y).hom = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hm] at hF
  have ha' : E x = a := E.apply_symm_apply a
  have hb' : E y = b := E.apply_symm_apply b
  let e : (E x ⟶[SSet.{u}] E y) = (a ⟶[SSet.{u}] b) := by rw [ha', hb']
  have hIso : (coherentNerveRightMappingIsoOfObjects a b).hom =
      (coherentNerveRightMappingIso x y).hom ≫ (rightMappingSingular v).map (eqToHom e) := rfl
  rw [hIso, ← Category.assoc, Adjunction.homEquiv_naturality_right_symm, hF, Category.assoc]
  congr 1
  change homMap ((coherentRealizationAdjunction.homEquiv _ C).symm q.val) F.property.1 F.property.2 ≫
    eqToHom e = homMap g ha hb
  subst g
  unfold homMap
  rw [Category.assoc, eqToHom_trans]

/-- The actual comparison from Q-realization to point-base straightening is invertible. -/
theorem isIso_pointBaseStraighteningComparison (X : SSet.{u}) : IsIso (pointBaseStraighteningComparison X) := by
  let QX := rightMappingRealization.obj X
  let T := (R).obj (rightMappingCone X)
  let a := vertexOf (pointBaseSource X)
  let b := vertexOf (pointBaseTarget X)
  let W := SimplicialWalkingArrow.asSCat QX
  let p : W := SimplicialWalkingArrow.source QX
  let q : W := SimplicialWalkingArrow.target QX
  let k := pointBaseStraighteningComparison X
  let i := (SimplicialWalkingArrow.markedFunctorEquiv QX a b).symm k
  let j := (pointBaseMarkedFunctorEquiv X p q).symm (𝟙 QX)
  let jHom : pointBaseStraightening X ⟶ QX := homMap j.val j.property.1 j.property.2
  have hi : homMap i.val i.property.1 i.property.2 = k :=
    (SimplicialWalkingArrow.markedFunctorEquiv_apply QX a b i).symm.trans
      ((SimplicialWalkingArrow.markedFunctorEquiv QX a b).apply_symm_apply k)
  have hj : k ≫ jHom = 𝟙 QX := (pointBaseMarkedFunctorEquiv X p q).apply_symm_apply (𝟙 QX)
  let G : T ⟶ T := j.val ≫ i.val
  let F : MarkedEnrichedFunctor (A := T) a b a b :=
    ⟨G, (congrArg i.val.obj j.property.1).trans i.property.1,
      (congrArg i.val.obj j.property.2).trans i.property.2⟩
  let I : MarkedEnrichedFunctor (A := T) a b a b := ⟨𝟙 T, rfl, rfl⟩
  have hF : homMap F.val F.property.1 F.property.2 = jHom ≫ k :=
    (homMap_comp (F := j.val) (G := i.val) (H := F.val) rfl
      j.property.1 j.property.2 i.property.1 i.property.2 F.property.1 F.property.2).symm.trans
      (congrArg (jHom ≫ ·) hi)
  have hI : homMap I.val I.property.1 I.property.2 = 𝟙 (pointBaseStraightening X) := Category.comp_id _
  have e : F = I := by
    apply (pointBaseMarkedFunctorEquiv X a b).injective
    change k ≫ homMap F.val F.property.1 F.property.2 = k ≫ homMap I.val I.property.1 I.property.2
    rw [hF, hI, ← Category.assoc, hj, Category.id_comp, Category.comp_id]
  refine ⟨⟨jHom, hj, ?_⟩⟩
  rw [← hF, e, hI]

/-- Straightening over the terminal simplex is the actual Book Q-realization. -/
@[expose]
def pointBaseStraighteningIso (X : SSet.{u}) : rightMappingRealization.obj X ≅ pointBaseStraightening X := by
  let := isIso_pointBaseStraighteningComparison X
  exact asIso (pointBaseStraighteningComparison X)

@[simp] theorem pointBaseStraighteningIso_hom (X : SSet.{u}) :
    (pointBaseStraighteningIso X).hom = pointBaseStraighteningComparison X := rfl

private theorem pointBaseConeMap_source {X Y : SSet.{u}} (f : X ⟶ Y) :
    (rightMappingConeMap f).app (op ⦋0⦌) (pointBaseSource X) = pointBaseSource Y := by
  rw [pointBaseSource, ← SSet.yonedaEquiv_comp, rightMappingConeSource_map]

private theorem pointBaseConeMap_target {X Y : SSet.{u}} (f : X ⟶ Y) :
    (rightMappingConeMap f).app (op ⦋0⦌) (pointBaseTarget X) = pointBaseTarget Y := by
  rw [pointBaseTarget, ← SSet.yonedaEquiv_comp, rightMappingConeTarget_map]

/-- The map induced by the actual marked point-base cone map. -/
def pointBaseStraighteningMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    pointBaseStraightening X ⟶ pointBaseStraightening Y :=
  realizedHomMap (R) v (rightMappingConeMap f) (pointBaseConeMap_source f) (pointBaseConeMap_target f)

/-- The actual point-base comparison commutes with the marked cone maps. -/
theorem pointBaseStraighteningComparison_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    rightMappingRealization.map f ≫ pointBaseStraighteningComparison Y =
      pointBaseStraighteningComparison X ≫ pointBaseStraighteningMap f := by
  let g := rightMappingConeMap f
  let s := pointBaseSource Y
  let t := pointBaseTarget Y
  have h : (rightMappingSpaceConeEquiv X s t).symm
      ⟨g, coneLeg_eq_const _ g (pointBaseConeMap_source f), coneLeg_eq_const _ g (pointBaseConeMap_target f)⟩ =
          f ≫ pointBaseRightMappingInclusion Y := by
    apply (rightMappingSpaceConeEquiv X s t).injective
    apply Subtype.ext
    change ((rightMappingSpaceConeEquiv X s t) ((rightMappingSpaceConeEquiv X s t).symm _)).val = _
    rw [Equiv.apply_symm_apply, rightMappingSpaceConeEquiv_pre,
      pointBaseRightMappingInclusion_markedCone, Category.comp_id]
  unfold pointBaseStraighteningMap
  rw [← pointBaseComparison_post g (pointBaseConeMap_source f) (pointBaseConeMap_target f), h]
  simp only [pointBaseStraighteningComparison, CategoryTheory.Functor.map_comp, Category.assoc]

/-- Each generator is the original enriched map of its marked simplex. -/
theorem pointBaseStraighteningComparison_generator {X : SSet.{u}} {d : SimplexCategory}
    (a : SSet.stdSimplex.obj d ⟶ X) :
    (rightMappingRealizationStdSimplexIso (R) v).inv.app d ≫ rightMappingRealization.map a ≫
      pointBaseStraighteningComparison X = pointBaseStraighteningMap a := by
  let T := SSet.stdSimplex.{u}.obj d
  have hstd : (rightMappingRealizationStdSimplexIso (R) v).inv.app d ≫
      pointBaseStraighteningComparison T = 𝟙 (pointBaseStraightening T) := by
    unfold pointBaseStraighteningComparison
    refine (rightMappingComparison_ι (R) v (pointBaseSource T) (pointBaseTarget T)
      (pointBaseRightMappingInclusion T)).trans ?_
    exact realizedHomMap_id (R) v (pointBaseRightMappingInclusion_markedCone T) _ _
  rw [pointBaseStraighteningComparison_naturality, ← Category.assoc, hstd]
  exact Category.id_comp _

/-- The point-base straightening functor on actual maps of the total space. -/
@[expose]
def pointBaseStraighteningFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := pointBaseStraightening
  map := pointBaseStraighteningMap
  map_id X := by
    let := isIso_pointBaseStraighteningComparison X
    apply (cancel_epi (pointBaseStraighteningComparison X)).mp
    rw [← pointBaseStraighteningComparison_naturality, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f g := by
    let := isIso_pointBaseStraighteningComparison X
    apply (cancel_epi (pointBaseStraighteningComparison X)).mp
    rw [← pointBaseStraighteningComparison_naturality, ← Category.assoc,
      ← pointBaseStraighteningComparison_naturality, Category.assoc,
      ← pointBaseStraighteningComparison_naturality, CategoryTheory.Functor.map_comp, Category.assoc]

/-- The point-base straightening functor is naturally isomorphic to Q-realization
through the original marked comparison. -/
def pointBaseStraighteningFunctorIso : rightMappingRealization.{u} ≅ pointBaseStraighteningFunctor.{u} :=
  NatIso.ofComponents pointBaseStraighteningIso pointBaseStraighteningComparison_naturality

end

end HigherToposTheory
