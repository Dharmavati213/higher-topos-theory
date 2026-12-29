module

public import HigherToposTheory.Chapter4.RepresentableRightFibrations
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams

import all HigherToposTheory.Chapter4.RepresentableRightFibrations

import HigherToposTheory.Chapter4.InitialObjectDuality
import all HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.CovariantPerfectness
import all HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.RightMappingTranspose
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import Mathlib.Tactic.TFAE

/-!
# Corepresentable left fibrations

[HTT Remark 4.4.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=319)
(April 9, 2017, printed p. 301). The selected point and the map out of the
original covariant Hom are compared with the representability criterion
for the opposite fibration.
-/

public section

open CategoryTheory Limits Opposite SSet
open CategoryTheory.EnrichedCategory MonoidalCategory BraidedCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex homMap)
open scoped Simplicial MonoidalCategory

universe u v w

namespace HigherToposTheory

noncomputable section

/-- The inclusion of the chosen vertex of the original left fibration, over the original base. -/
abbrev leftFibrationPointInclusion {E S : SSet.{u}} (p : E ⟶ S) (x : E _⦋0⦌) :=
  rightFibrationPointInclusion p x

/-- A left fibration is corepresentable when its total space has an initial object. -/
def IsCorepresentableLeftFibration {E S : SSet.{u}} (p : E ⟶ S) : Prop :=
  leftFibrations p ∧ ∃ x : E _⦋0⦌, SimplicialMap.IsHInitial x

/-- The dual of HTT Remark 4.4.4.6 at a specified cocone vertex of the original diagram. -/
theorem isInfinityColimit_iff_isHInitial_simplicialUndercategory
    {K S : SSet.{u}} [S.Quasicategory] (d : K ⟶ S) (x : (simplicialUndercategory d) _⦋0⦌) :
    IsInfinityColimit d x ↔ SimplicialMap.IsHInitial x := by
  let := quasicategory_simplicialUndercategory d
  exact (SimplicialMap.isHInitial_iff_isInitial x).symm

/-- The original diagram undercategory is a corepresentable left fibration exactly when
the diagram has a colimit. -/
theorem isCorepresentableLeftFibration_simplicialUndercategoryProjection_iff
    {K S : SSet.{u}} [S.Quasicategory] (d : K ⟶ S) :
    IsCorepresentableLeftFibration (simplicialUndercategoryProjection d) ↔
      ∃ x, IsInfinityColimit d x := by
  constructor
  · rintro ⟨_, x, hx⟩
    exact ⟨x, (isInfinityColimit_iff_isHInitial_simplicialUndercategory d x).2 hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨(isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection d), x,
      (isInfinityColimit_iff_isHInitial_simplicialUndercategory d x).1 hx⟩

set_option backward.isDefEq.respectTransparency false in
private theorem contravariantHEquivalences_op_pointInclusion_iff
    {E S : SSet.{u}} (p : E ⟶ S) (x : E _⦋0⦌) :
    contravariantHEquivalences S.op
        (rightFibrationPointInclusion (opFunctor.map p) (opObjEquiv.symm x)) ↔
      covariantHEquivalences S (leftFibrationPointInclusion p x) := by
  let f := leftFibrationPointInclusion p x
  let g := rightFibrationPointInclusion (opFunctor.map p) (opObjEquiv.symm x)
  let q : (Δ[0] : SSet.{u}) ⟶ E := SSet.const x
  let O := opFunctor.{u}
  let e := stdSimplex.opIso.{u} ⦋0⦌
  let a : (overOpFunctor S).obj (Over.mk (q ≫ p)) ≅
      Over.mk ((SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ E.op) ≫ O.map p) :=
    Over.isoMk e (by
      change e.hom ≫ SSet.const (opObjEquiv.symm x) ≫ O.map p = O.map (q ≫ p)
      rw [← Category.assoc, ← opFunctor_map_const_vertex, O.map_comp])
  let i : Arrow.mk ((overOpFunctor S).map f) ≅ Arrow.mk g :=
    Arrow.isoMk a (Iso.refl _) (by
      apply Over.OverMorphism.ext
      have ha : a.hom.left = e.hom := Over.isoMk_hom_left _ _
      have hg : g.left = SSet.const (X := (Δ[0] : SSet.{u})) (opObjEquiv.symm x) := by
        with_unfolding_all rfl
      have hf : ((overOpFunctor S).map f).left = O.map q := by
        with_unfolding_all rfl
      simpa only [Over.comp_left, Arrow.mk_hom, Iso.refl_hom, Over.id_left, Category.comp_id,
        ha, hg, hf] using (opFunctor_map_const_vertex x).symm)
  rw [contravariantHEquivalences_iff g, covariantHEquivalences_eq_inverseImage,
    covariantHEquivalences_eq_inverseImage]
  let F := overOpFunctor S.op ⋙ simplicialRelativeLeftConeFunctor S.op.op
  exact (MorphismProperty.arrow_mk_iso_iff SSet.categoricalEquivalences
    ((Functor.mapIso F.mapArrow i).symm)).trans
    (MorphismProperty.arrow_mk_iso_iff SSet.categoricalEquivalences
      (Arrow.isoOfNatIso (relativeLeftConeDoubleOpIso S) (Arrow.mk f)))

section CoherentOpposition

open NativeCoherentOpposite (L M Lstd Mstd stdOpOrdinal extensionExists sizeZeroHom)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentRealizationOpIso_std (d : SimplexCategory) :
    (coherentRealizationStdSimplexIso.app d).inv ≫
      coherentRealization.map (SSet.stdSimplex.opIso.{u} d).inv ≫
      NativeCoherentOpposite.coherentRealizationOpIso.hom.app (SSet.stdSimplex.{u}.obj d) =
    NativeCoherentOpposite.revForward d ≫
      NativeCoherentOpposite.enrichedOp.map (coherentRealizationStdSimplexIso.app d).inv := by
  let : PreservesColimits NativeCoherentOpposite.enrichedOp.{u} :=
    NativeCoherentOpposite.opEquiv.{u}.toAdjunction.leftAdjoint_preservesColimits
  let : PreservesColimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.{u}.toAdjunction.leftAdjoint_preservesColimits
  let := extensionExists (SimplexCategory.rev ⋙ cosimplicialThickening.{u})
  let := extensionExists (cosimplicialThickening.{u} ⋙ NativeCoherentOpposite.enrichedOp.{u})
  let : PreservesColimitsOfSize.{0,u} L.{u} := sizeZeroHom L.{u}
  let : PreservesColimitsOfSize.{0,u} M.{u} := sizeZeroHom M.{u}
  let : L.{u}.IsLeftKanExtension Lstd.{u}.inv :=
    Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} Lstd.{u}
  let : M.{u}.IsLeftKanExtension Mstd.{u}.inv :=
    Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} Mstd.{u}
  have h := L.{u}.descOfIsLeftKanExtension_fac_app Lstd.{u}.inv M.{u}
    (stdOpOrdinal.{u}.hom ≫ Mstd.{u}.inv) d
  change (((coherentRealizationStdSimplexIso.app d).inv ≫
        coherentRealization.map (SSet.stdSimplex.opIso.{u} d).inv) ≫ 𝟙 _) ≫
      NativeCoherentOpposite.coherentRealizationOpIso.hom.app (SSet.stdSimplex.{u}.obj d) =
    NativeCoherentOpposite.revForward d ≫
      NativeCoherentOpposite.enrichedOp.map (coherentRealizationStdSimplexIso.app d).inv ≫ 𝟙 _ at h
  simpa only [Category.comp_id, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
private theorem coherentRealization_adjunct_op {S : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (F : coherentRealization.obj S ⟶ B) :
    coherentRealizationAdjunction.homEquiv _ _
        (NativeCoherentOpposite.coherentRealizationOpIso.hom.app S ≫
          NativeCoherentOpposite.enrichedOp.map F) =
      SSet.opFunctor.map (coherentRealizationAdjunction.homEquiv _ _ F) ≫
        (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} B)).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  let k : SSet.stdSimplex.obj d.unop ⟶ S := SSet.yonedaEquiv.symm (opObjEquiv z)
  have hk : SSet.yonedaEquiv k = opObjEquiv z := Equiv.apply_symm_apply _ _
  have hz : z = SSet.yonedaEquiv ((stdSimplex.opIso d.unop).inv ≫ opFunctor.map k) := by
    rw [yonedaEquiv_map_op, hk, Equiv.symm_apply_apply]
  conv_lhs =>
    rw [hz, coherentRealizationAdjunction_generator]
  change _ = NativeCoherentOpposite.revForward d.unop ≫
    NativeCoherentOpposite.enrichedOp.map
      ((coherentRealizationAdjunction.homEquiv _ _ F).app d (opObjEquiv z))
  rw [← hk, coherentRealizationAdjunction_generator, Functor.map_comp]
  let j := NativeCoherentOpposite.coherentRealizationOpIso.{u}
  let R := coherentRealization.{u}
  let P := SSet.stdSimplex.{u}.obj d.unop
  let e := (SSet.stdSimplex.opIso.{u} d.unop).inv
  let i := (coherentRealizationStdSimplexIso.{u}.app d.unop).inv
  let G := NativeCoherentOpposite.enrichedOp.{u}
  change i ≫ (R.map e ≫ R.map (opFunctor.map k)) ≫ j.hom.app S ≫ G.map F =
    (NativeCoherentOpposite.stdOppositeIso.{u} d.unop).hom ≫ G.map (i ≫ R.map k ≫ F)
  have h : R.map (opFunctor.map k) ≫ j.hom.app S =
      j.hom.app P ≫ G.map (R.map k) := j.hom.naturality k
  have hstd : i ≫ R.map e ≫ j.hom.app P =
      (NativeCoherentOpposite.stdOppositeIso.{u} d.unop).hom ≫ G.map i :=
    coherentRealizationOpIso_std _
  have h₁ := congrArg (fun g ↦ i ≫ R.map e ≫ g ≫ G.map F) h
  have h₂ := congrArg (fun g ↦ g ≫ G.map (R.map k) ≫ G.map F) hstd
  calc
    _ = i ≫ R.map e ≫ j.hom.app P ≫ G.map (R.map k) ≫ G.map F := by
      simpa only [Category.assoc] using h₁
    _ = _ := by simpa only [Category.assoc, G.map_comp] using h₂


open NativeCoherentOpposite (revForward revPaths rev revPath)
open SimplicialThickening (uliftOrdinalHomIso uliftOrdinalHomIso_hom_app_obj_I)

private abbrev liftSet := SSet.uliftFunctor.{u + 1, u}

private theorem liftComposition_op {C : Type v} [EnrichedCategory SSet.{u} C] (x y z : C) :
    eComp SSet.{u + 1} (C := (TransportEnrichment liftSet.{u} C)ᵒᵖ) (op z) (op y) (op x) =
      eComp SSet.{u + 1} (C := TransportEnrichment liftSet.{u} Cᵒᵖ) (op z) (op y) (op x) := by
  let A := x ⟶[SSet.{u}] y
  let B := y ⟶[SSet.{u}] z
  let e := eComp SSet.{u} x y z
  change (β_ (liftSet.obj B) (liftSet.obj A)).hom ≫
      (Functor.LaxMonoidal.μ liftSet A B ≫ liftSet.map e) =
    Functor.LaxMonoidal.μ liftSet B A ≫ liftSet.map ((β_ B A).hom ≫ e)
  let : PreservesFiniteProducts liftSet.{u} := by unfold liftSet SSet.uliftFunctor; infer_instance
  let : liftSet.{u}.Braided := Functor.Braided.ofChosenFiniteProducts _
  rw [Functor.map_comp, Functor.LaxBraided.braided_assoc]

private def liftOpposite (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SSet.{u + 1} (TransportEnrichment liftSet.{u} C)ᵒᵖ
      (TransportEnrichment liftSet.{u} Cᵒᵖ) where
  obj x := op x.unop
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact liftComposition_op (show C from z.unop) (show C from y.unop) (show C from x.unop)

private def lowerOpposite (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SSet.{u + 1} (TransportEnrichment liftSet.{u} Cᵒᵖ)
      (TransportEnrichment liftSet.{u} C)ᵒᵖ where
  obj x := op (show Cᵒᵖ from x).unop
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact (liftComposition_op (show Cᵒᵖ from z).unop (show Cᵒᵖ from y).unop
      (show Cᵒᵖ from x).unop).symm

private abbrev liftOppositeKan :
    NativeCoherentOpposite.O (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) ⟶
      simplicialEnrichmentULift.{u, u + 1} (KanCat.{u}ᵒᵖ) :=
  liftOpposite KanCat.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem liftOrdinal_reverse (d : SimplexCategory) (i j : Fin (d.len + 1)) :
    (uliftOrdinalHomIso.{u, u + 1} d.len i j).hom ≫
        (revForward.{u + 1} d).map ⟨ULift.up.{u + 1} i⟩ ⟨ULift.up.{u + 1} j⟩ =
      liftSet.map ((revForward.{u} d).map ⟨ULift.up.{u} i⟩ ⟨ULift.up.{u} j⟩) ≫
        (uliftOrdinalHomIso.{u, u + 1} d.len j.rev i.rev).hom := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin (C := SimplicialThickening.Path (ULift.up.{u + 1} j.rev) (ULift.up.{u + 1} i.rev))
    (n := n)
  funext k
  apply SimplicialThickening.Path.ext
  change rev '' (((uliftOrdinalHomIso.{u, u + 1} d.len i j).hom.app n p).obj k).I =
    (((uliftOrdinalHomIso.{u, u + 1} d.len j.rev i.rev).hom.app n
      ⟨p.down ⋙ revPaths (ULift.up.{u} i) (ULift.up.{u} j)⟩).obj k).I
  rw [uliftOrdinalHomIso_hom_app_obj_I, uliftOrdinalHomIso_hom_app_obj_I]
  change _ = (fun a : ULift.{u} (Fin (d.len + 1)) ↦ ULift.up.{u + 1} a.down) ''
    (rev '' (p.down.obj k).I)
  rw [Set.image_image, Set.image_image]

set_option backward.isDefEq.respectTransparency false in
private theorem liftOrdinalEnrichedFunctor_reverse (d : SimplexCategory) :
    let T := cosimplicialThickening.{u}.obj d
    let A := uliftOrdinalEnrichedFunctor.{u, u + 1} d.len
    A.comp _ (revForward.{u + 1} d) =
      (enrichedFunctorTransport liftSet (revForward.{u} d)).comp _
        ((lowerOpposite T).comp _ (enrichedOppositeFunctor A)) := by
  dsimp only
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) ?_
  intro x y
  change SimplicialThickening (ULift.{u} (Fin (d.len + 1))) at x y
  obtain ⟨⟨i⟩⟩ := x
  obtain ⟨⟨j⟩⟩ := y
  simp only [EnrichedFunctor.comp_map, lowerOpposite, enrichedOppositeFunctor,
    Category.comp_id, Category.id_comp, eqToHom_refl]
  exact liftOrdinal_reverse d i j

private theorem liftEnrichedFunctor_op {A : Type v} {B : Type w} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] (F : EnrichedFunctor SSet.{u} A B) :
    enrichedFunctorTransport liftSet (enrichedOppositeFunctor F) =
      (lowerOpposite A).comp SSet.{u + 1}
        ((enrichedOppositeFunctor (enrichedFunctorTransport liftSet F)).comp _ (liftOpposite B)) := by
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) ?_
  intro x y
  let f := liftSet.map (F.map (show Aᵒᵖ from y).unop (show Aᵒᵖ from x).unop)
  change f ≫ 𝟙 _ = 𝟙 _ ≫ f ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem nerveLift_op :
    (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1}
        (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}))).hom ≫
      simplicialNerveFunctor.map liftOppositeKan ≫
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).hom =
    SSet.opFunctor.map (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).hom ≫
      (simplicialNerveOppositeIso KanCat.{u}).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let y := opObjEquiv x
  let z := nerveSimplexEquiv.{u, u + 1} KanCat.{u} d y
  let l := uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len
  let r := revForward.{u + 1} d.unop
  let r' := revForward.{u} d.unop
  let T := cosimplicialThickening.{u}.obj d.unop
  let V := SSet.{u + 1}
  change nerveSimplexEquiv.{u, u + 1} (KanCat.{u}ᵒᵖ) d
      ((r.comp V (enrichedOppositeFunctor y)).comp V liftOppositeKan) =
    r'.comp SSet.{u} (enrichedOppositeFunctor z)
  apply (enrichedFunctorTransportEquiv liftSet fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport liftSet (nerveSimplexEquiv (KanCat.{u}ᵒᵖ) d _) =
    enrichedFunctorTransport liftSet (r'.comp SSet.{u} (enrichedOppositeFunctor z))
  have hz : enrichedFunctorTransport liftSet z = l.comp V y :=
    nerveSimplexEquiv_transport KanCat.{u} d y
  have ho :
      enrichedOppositeFunctor (l.comp V y) = (enrichedOppositeFunctor l).comp V
        (enrichedOppositeFunctor y) := rfl
  rw [nerveSimplexEquiv_transport, enrichedFunctorTransport_comp, liftEnrichedFunctor_op, hz, ho]
  have h : l.comp V r = (enrichedFunctorTransport liftSet r').comp V
      ((lowerOpposite T).comp V (enrichedOppositeFunctor l)) :=
    liftOrdinalEnrichedFunctor_reverse d.unop
  have hh := congrArg (fun a ↦ (a.comp V (enrichedOppositeFunctor y)).comp V liftOppositeKan) h
  dsimp only [V] at hh ⊢
  simpa only [EnrichedFunctor.comp_assoc] using hh

end CoherentOpposition

section Classifier

variable {E S : SSet.{u + 1}}

local notation "R" => coherentRealization
local notation "N" => simplicialNerveFunctor
local notation "vtx" => coherentRealizationObjectsIso
local notation "O" => SSet.opFunctor
local notation "Rev" => NativeCoherentOpposite.coherentRealizationOpIso
local notation "EnrOp" => NativeCoherentOpposite.enrichedOp

/-- The original pointed pullback of a covariant spaces-valued classifier. -/
abbrev leftFibrationClassifierPullback (b : S ⟶ spaces.{u}) : Over S :=
  Over.mk (pullback.snd pointedSpacesProjection b)

/-- Reversal preserves the strict pullback of the original pointed projection. -/
def leftFibrationClassifierOpIso (b : S ⟶ spaces.{u}) :
    (overOpFunctor S).obj (leftFibrationClassifierPullback b) ≅
      rightFibrationClassifierPullback ((O).map b) :=
  let : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let h := SSet.opFunctor.{u + 1}.map_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
  Over.isoMk h.isoPullback h.isoPullback_hom_snd

/-- Reverse the supplied original comparison and use the mounted identification of the
right classifying pullbacks. -/
def leftFibrationClassifierComparisonOp {p : E ⟶ S} {b : S ⟶ spaces.{u}}
    (f : Over.mk p ⟶ leftFibrationClassifierPullback b) :
    Over.mk ((O).map p) ⟶ rightFibrationAmbientClassifierPullback ((O).map b) :=
  (overOpFunctor S).map f ≫ (leftFibrationClassifierOpIso b).hom ≫
    (rightFibrationAmbientClassifierIso ((O).map b)).inv

private theorem leftFibrationClassifierComparisonOp_categoricalEquivalence {p : E ⟶ S}
    {b : S ⟶ spaces.{u}} (f : Over.mk p ⟶ leftFibrationClassifierPullback b)
    (hf : SimplicialMap.IsCategoricalEquivalence f.left) :
    SimplicialMap.IsCategoricalEquivalence (leftFibrationClassifierComparisonOp f).left := by
  let e := leftFibrationClassifierOpIso b
  let i := rightFibrationAmbientClassifierIso ((O).map b)
  have : IsIso e.hom.left := ((Over.forget S.op).mapIso e).isIso_hom
  have : IsIso i.inv.left := ((Over.forget S.op).mapIso i).isIso_inv
  have h := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences ((O).map f.left)
    ((SSet.categoricalEquivalences_op_iff _).2 hf.categoricalEquivalences)
  change SimplicialMap.IsCategoricalEquivalence ((O).map f.left ≫ e.hom.left ≫ i.inv.left)
  exact h.comp ((SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _))

/-- The lifted Kan enrichment, with morphisms oriented as in the original classifier. -/
abbrev coherentCovariantSpaces := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}

/-- The coherent label of the given covariant diagram, using the lift of its original nerve. -/
def coherentCovariantSpacesLabel (b : S ⟶ spaces.{u}) :
    (R).obj S ⟶ coherentCovariantSpaces.{u} :=
  (coherentRealizationAdjunction.homEquiv _ _).symm
    (b ≫ (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv)

/-- The original label transposes to the given covariant classifying map in the lifted nerve. -/
theorem coherentCovariantSpacesLabel_adjunct (b : S ⟶ spaces.{u}) :
    coherentRealizationAdjunction.homEquiv _ _ (coherentCovariantSpacesLabel b) =
      b ≫ (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv :=
  Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
private theorem coherentCovariantSpacesLabel_op (b : S ⟶ spaces.{u}) :
    coherentOppositeSpacesLabel ((O).map b) = (Rev).hom.app S ≫
      (EnrOp).map (coherentCovariantSpacesLabel b) ≫ liftOppositeKan := by
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  let F := coherentCovariantSpacesLabel b
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)
  let i := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  have h :
      coherentRealizationAdjunction.homEquiv _ _ (coherentOppositeSpacesLabel ((O).map b)) =
        coherentRealizationAdjunction.homEquiv _ _ (((Rev).hom.app S ≫ (EnrOp).map F) ≫ liftOppositeKan) := by
    rw [rightFibrationClassifierLabel_adjunct, Adjunction.homEquiv_naturality_right,
      coherentRealization_adjunct_op]
    change (O).map b ≫ (simplicialNerveOppositeIso KanCat.{u}).hom ≫ e.inv =
      ((O).map (coherentRealizationAdjunction.homEquiv _ _ F) ≫ _) ≫ _
    rw [show coherentRealizationAdjunction.homEquiv _ _ F = b ≫ i.inv from
      coherentCovariantSpacesLabel_adjunct b]
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hN := nerveLift_op.{u}
    change (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1}
      coherentCovariantSpaces.{u})).hom ≫ (N).map liftOppositeKan ≫ e.hom =
      (O).map i.hom ≫ (simplicialNerveOppositeIso KanCat.{u}).hom at hN
    rw [hN, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa only [Category.assoc] using h

local notation "atVertex" => vertex coherentRealization coherentRealizationObjectsIso

/-- The Kan label at a vertex is the value of the original diagram in spaces. -/
theorem coherentCovariantSpacesLabel_vertex (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :
    (show KanCat.{u} from (coherentCovariantSpacesLabel b).obj (atVertex s)) =
      spaces.vertexEquiv (b.app (op ⦋0⦌) s) := by
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let g := b ≫ e.inv
  have h := LeanFormalizations.Quasicategories.rightMappingAdjoint_vertex vtx coherentRealizationAdjunction g
    (a := s) rfl
  rw [← coherentNerveVertexEquiv_apply] at h
  change (coherentCovariantSpacesLabel b).obj (atVertex s) =
    coherentNerveVertexEquiv coherentCovariantSpaces.{u} (g.app (op ⦋0⦌) s) at h
  rw [← simplicialNerveEnrichmentULiftIso_vertex] at h
  change _ = spaces.vertexEquiv ((g ≫ e.hom).app (op ⦋0⦌) s) at h
  simpa only [g, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

private theorem coherentCovariantSpacesLabel_op_vertex (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :
    (coherentOppositeSpacesLabel ((O).map b)).obj (atVertex (opObjEquiv.symm s)) =
      op ((coherentCovariantSpacesLabel b).obj (atVertex s)) := by
  rw [coherentCovariantSpacesLabel_op]
  change liftOppositeKan.obj (((EnrOp).map (coherentCovariantSpacesLabel b)).obj
      (((Rev).hom.app S).obj (atVertex (opObjEquiv.symm s)))) = _
  rw [coherentRealizationOpIso_hom_vertex]
  rfl

/-- The one-point space in the lifted covariant enrichment. -/
abbrev coherentCovariantSpacesPoint : coherentCovariantSpaces.{u} := onePointSpace.{u}

local notation "leftPoint" => coherentCovariantSpacesPoint

/-- The lifted Kan complex at the original vertex of the classifier. -/
abbrev leftFibrationClassifierValue (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :=
  (SSet.uliftFunctor.{u + 1, u}).obj
    (show KanCat.{u} from (coherentCovariantSpacesLabel b).obj (atVertex s)).obj

private abbrev oppositePointHom (a : coherentOppositeSpaces.{u}) :=
  a ⟶[SSet.{u + 1}] coherentOppositeSpacesPoint

private abbrev oppositeValue (a : coherentOppositeSpaces.{u}) :=
  liftSet.obj (show KanCat.{u}ᵒᵖ from a).unop.obj

private abbrev pointedComparisonOp {p : E ⟶ S} {b : S ⟶ spaces.{u}}
    (f : Over.mk p ⟶ leftFibrationClassifierPullback b) :=
  (overOpFunctor S).map f ≫ (leftFibrationClassifierOpIso b).hom

/-- The chosen point, transported to the forward enriched Hom from the one-point space
into the value of the original classifier. -/
def leftFibrationClassifierPoint {p : E ⟶ S} (x : E _⦋0⦌) {b : S ⟶ spaces.{u}}
    (f : Over.mk p ⟶ leftFibrationClassifierPullback b) :
    𝟙_ SSet.{u + 1} ⟶ (leftPoint ⟶[SSet.{u + 1}]
      (coherentCovariantSpacesLabel b).obj (atVertex (p.app (op ⦋0⦌) x))) :=
  rightFibrationClassifierPoint (opObjEquiv.symm x) (pointedComparisonOp f) ≫
    eqToHom (congrArg oppositePointHom
      (coherentCovariantSpacesLabel_op_vertex b (p.app (op ⦋0⦌) x)))

/-- The point of the original classifier's lifted Kan complex. -/
def leftFibrationClassifierValuePoint {p : E ⟶ S} (x : E _⦋0⦌) {b : S ⟶ spaces.{u}}
    (f : Over.mk p ⟶ leftFibrationClassifierPullback b) :
    𝟙_ SSet.{u + 1} ⟶ leftFibrationClassifierValue b (p.app (op ⦋0⦌) x) :=
  leftFibrationClassifierPoint x f ≫
    (coherentPointedRepresentableValueIso
      (op ((coherentCovariantSpacesLabel b).obj (atVertex (p.app (op ⦋0⦌) x))))).hom

private def oppositeEvaluation (a c : coherentOppositeSpaces.{u})
    (η : 𝟙_ SSet.{u + 1} ⟶ oppositePointHom c) :
    (a ⟶[SSet.{u + 1}] c) ⟶ oppositeValue a :=
  (ρ_ _).inv ≫ _ ◁ η ≫ eComp SSet.{u + 1} a c coherentOppositeSpacesPoint ≫
    (coherentPointedRepresentableValueIso a).hom

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeEvaluation_relabel {a a' c c' : coherentOppositeSpaces.{u}}
    (ha : a = a') (hc : c = c') (η : 𝟙_ SSet.{u + 1} ⟶ oppositePointHom c) :
    oppositeEvaluation a c η ≫ eqToHom (congrArg oppositeValue ha) =
      eqToHom (congrArg₂ (fun a c : coherentOppositeSpaces.{u} ↦ a ⟶[SSet.{u + 1}] c) ha hc) ≫
        oppositeEvaluation a' c' (η ≫ eqToHom (congrArg oppositePointHom hc)) := by
  subst a' c'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeEvaluation_forward (a c : coherentCovariantSpaces.{u})
    (η : 𝟙_ SSet.{u + 1} ⟶ (leftPoint ⟶[SSet.{u + 1}] c)) :
    oppositeEvaluation (op a) (op c) η =
      (λ_ _).inv ≫ η ▷ _ ≫ eComp SSet.{u + 1} leftPoint c a ≫
        (coherentPointedRepresentableValueIso (op a)).hom := by
  unfold oppositeEvaluation
  have h := liftComposition_op (show KanCat.{u} from leftPoint) (show KanCat.{u} from c)
    (show KanCat.{u} from a)
  change (β_ _ _).hom ≫ eComp SSet.{u + 1} leftPoint c a =
    eComp SSet.{u + 1} (C := coherentOppositeSpaces.{u}) (op a) (op c) coherentOppositeSpacesPoint at h
  let Z := c ⟶[SSet.{u + 1}] a
  let P := leftPoint ⟶[SSet.{u + 1}] c
  let m := eComp SSet.{u + 1} leftPoint c a
  let t := (coherentPointedRepresentableValueIso (op a)).hom
  calc
    _ = (ρ_ Z).inv ≫ Z ◁ η ≫ (β_ Z P).hom ≫ m ≫ t := by
      have hk := congrArg (fun k ↦ (ρ_ Z).inv ≫ Z ◁ η ≫ k ≫ t) h.symm
      simp only [Category.assoc] at hk
      with_unfolding_all exact hk
    _ = _ := by rw [braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc]

/-- The actual covariant corepresenting map. Apply the original classifier to the
coherent Hom from the base image of the chosen vertex and evaluate at the chosen point. -/
def leftFibrationClassifierCorepresentingMap {p : E ⟶ S} (x : E _⦋0⦌)
    {b : S ⟶ spaces.{u}} (f : Over.mk p ⟶ leftFibrationClassifierPullback b) (s : S _⦋0⦌) :
    (atVertex (p.app (op ⦋0⦌) x) ⟶[SSet.{u + 1}] atVertex s) ⟶
      leftFibrationClassifierValue b s :=
  let L := coherentCovariantSpacesLabel b
  let c := atVertex (p.app (op ⦋0⦌) x)
  let a := atVertex s
  L.map c a ≫ (λ_ _).inv ≫ leftFibrationClassifierPoint x f ▷ _ ≫
    eComp SSet.{u + 1} leftPoint (L.obj c) (L.obj a) ≫
    (coherentPointedRepresentableValueIso (op (L.obj a))).hom

private def leftClassifierValueOpIso (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :
    oppositeValue ((coherentOppositeSpacesLabel ((O).map b)).obj (atVertex (opObjEquiv.symm s))) ≅
      leftFibrationClassifierValue b s :=
  eqToIso (congrArg oppositeValue (coherentCovariantSpacesLabel_op_vertex b s))

set_option backward.isDefEq.respectTransparency false in
private theorem classifierOp_homMap (b : S ⟶ spaces.{u}) (c s : S _⦋0⦌) :
    let L := coherentCovariantSpacesLabel b
    let M := coherentOppositeSpacesLabel ((O).map b)
    (coherentRealizationOpHomIso c s).hom ≫ L.map (atVertex c) (atVertex s) =
      M.map (atVertex (opObjEquiv.symm s)) (atVertex (opObjEquiv.symm c)) ≫
        eqToHom (congrArg₂ (fun a z : coherentOppositeSpaces.{u} ↦ a ⟶[SSet.{u + 1}] z)
          (coherentCovariantSpacesLabel_op_vertex b s) (coherentCovariantSpacesLabel_op_vertex b c)) := by
  dsimp only
  let L := coherentCovariantSpacesLabel b
  let M := coherentOppositeSpacesLabel ((O).map b)
  let G := (EnrOp).map L ≫ liftOppositeKan
  let j := (Rev).hom.app S
  have h := RightMappingComparison.homMap_comp
    (F := j) (G := G) (H := M) (coherentCovariantSpacesLabel_op b).symm
    (coherentRealizationOpIso_hom_vertex s) (coherentRealizationOpIso_hom_vertex c)
    (s := op (L.obj (atVertex s))) (t := op (L.obj (atVertex c))) rfl rfl
    (coherentCovariantSpacesLabel_op_vertex b s) (coherentCovariantSpacesLabel_op_vertex b c)
  have hg : homMap G (a := op (atVertex s)) (b := op (atVertex c))
      (c := op (L.obj (atVertex s))) (d := op (L.obj (atVertex c))) rfl rfl =
      L.map (atVertex c) (atVertex s) := by
    change (L.map (atVertex c) (atVertex s) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.comp_id]
  have hj : (coherentRealizationOpHomIso c s).hom =
      homMap j (coherentRealizationOpIso_hom_vertex s) (coherentRealizationOpIso_hom_vertex c) := rfl
  rw [hj, ← hg, h]
  rfl

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem leftClassifierMap_op {p : E ⟶ S} (x : E _⦋0⦌)
    {b : S ⟶ spaces.{u}} (f : Over.mk p ⟶ leftFibrationClassifierPullback b) (s : S _⦋0⦌) :
    rightFibrationClassifierRepresentingMap (opObjEquiv.symm x) (pointedComparisonOp f)
        (opObjEquiv.symm s) ≫ (leftClassifierValueOpIso b s).hom =
      (coherentRealizationOpHomIso (p.app (op ⦋0⦌) x) s).hom ≫
        leftFibrationClassifierCorepresentingMap x f s := by
  let c := p.app (op ⦋0⦌) x
  let M := coherentOppositeSpacesLabel ((O).map b)
  let a' := atVertex (opObjEquiv.symm s)
  let c' := atVertex (opObjEquiv.symm c)
  let η : 𝟙_ SSet.{u + 1} ⟶ oppositePointHom (M.obj c') :=
    rightFibrationClassifierPoint (opObjEquiv.symm x) (pointedComparisonOp f)
  rw [rightFibrationClassifierRepresentingMap_eq_action]
  have h : (ρ_ _).inv ≫ _ ◁ η ≫
        M.map a' c' ▷ oppositePointHom (M.obj c') =
      M.map a' c' ≫ (ρ_ _).inv ≫ _ ◁ η := by
    let m := M.map a' c'
    exact (congrArg (fun k ↦ (ρ_ (a' ⟶[SSet.{u + 1}] c')).inv ≫ k)
      (whisker_exchange m η)).trans (by
        rw [← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc])
  change ((ρ_ _).inv ≫ _ ◁ η ≫
      M.map a' c' ▷ oppositePointHom (M.obj c') ≫
      eComp SSet.{u + 1} (M.obj a') (M.obj c') coherentOppositeSpacesPoint ≫
      (coherentPointedRepresentableValueIso (M.obj a')).hom) ≫
      (leftClassifierValueOpIso b s).hom = _
  simp only [Category.assoc]
  rw [reassoc_of% h]
  change M.map a' c' ≫ oppositeEvaluation (M.obj a') (M.obj c') η ≫
      eqToHom (congrArg oppositeValue (coherentCovariantSpacesLabel_op_vertex b s)) = _
  rw [oppositeEvaluation_relabel (coherentCovariantSpacesLabel_op_vertex b s)
    (coherentCovariantSpacesLabel_op_vertex b c), ← Category.assoc, ← classifierOp_homMap]
  rw [Category.assoc, oppositeEvaluation_forward]
  rfl

private def classifierFiberOpIso (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :
    (pullback (leftFibrationClassifierPullback b).hom
      (SSet.const s : Δ[0] ⟶ S)).op ≅
    pullback (rightFibrationClassifierPullback ((O).map b)).hom
      (SSet.const (opObjEquiv.symm s) : Δ[0] ⟶ S.op) :=
  (isPullback_oppositeVertexFiber (leftFibrationClassifierPullback b).hom s
    (rightFibrationClassifierPullback ((O).map b)).hom
    ((Over.forget S.op).mapIso (leftFibrationClassifierOpIso b))
    (leftFibrationClassifierOpIso b).hom.w).isoPullback

/-- The classifier value, with its simplices reversed, maps to the strict fiber of the
original pointed pullback. Reversal leaves the selected connected component unchanged
under the canonical identification of components. -/
def leftFibrationClassifierFiberComparison (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :
    (leftFibrationClassifierValue b s).op ⟶
      pullback (leftFibrationClassifierPullback b).hom (SSet.const s : Δ[0] ⟶ S) :=
  (O).map ((leftClassifierValueOpIso b s).inv ≫
      rightFibrationClassifierFiberComparison ((O).map b) (opObjEquiv.symm s)) ≫
    (O).map (classifierFiberOpIso b s).inv ≫ (opFunctorCompOpFunctorIso.app _).hom

/-- The comparison identifies the original fiber and the reversed Kan value in the
homotopy category. -/
theorem isIso_leftFibrationClassifierFiberComparison (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (leftFibrationClassifierFiberComparison b s)) := by
  let j := rightFibrationClassifierFiberComparison ((O).map b) (opObjEquiv.symm s)
  have : IsIso (toKanHomotopyCategory.map j) :=
    isIso_rightFibrationClassifierFiberComparison _ _
  have h : IsIso (toKanHomotopyCategory.map ((leftClassifierValueOpIso b s).inv ≫ j)) := by
    rw [Functor.map_comp]
    infer_instance
  let g := (O).map ((leftClassifierValueOpIso b s).inv ≫ j)
  have : IsIso (toKanHomotopyCategory.map g) := by
    change IsIso (toKanHomotopyCategory.map ((O).map ((leftClassifierValueOpIso b s).inv ≫ j)))
    rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      simplicialGeometricWeakEquivalences_opFunctor_map_iff,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    exact h
  change IsIso (toKanHomotopyCategory.map
    (g ≫ (O).map (classifierFiberOpIso b s).inv ≫ (opFunctorCompOpFunctorIso.app _).hom))
  let L := toKanHomotopyCategory.{u + 1}
  let e := (O).map (classifierFiberOpIso b s).inv
  let k := (opFunctorCompOpFunctorIso.{u + 1}.app
    (pullback (leftFibrationClassifierPullback b).hom (SSet.const s : Δ[0] ⟶ S))).hom
  change IsIso (L.map (g ≫ e ≫ k))
  rw [L.map_comp, L.map_comp]
  infer_instance

private def fiberPoint {X Y : SSet.{u + 1}} {p : X ⟶ S} {q : Y ⟶ S} (x : X _⦋0⦌)
    (f : Over.mk p ⟶ Over.mk q) :
    𝟙_ SSet.{u + 1} ⟶ pullback q (SSet.const (p.app (op ⦋0⦌) x) : Δ[0] ⟶ S) :=
  SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 1}) ≫
    pullback.lift (SSet.const x ≫ f.left) (𝟙 _) (by
      have h : f.left ≫ q = p := f.w
      rw [Category.assoc, h, SSet.const_comp, Category.id_comp])

/-- The original chosen vertex mapped into the strict fiber of the original classifier. -/
def leftFibrationClassifierFiberPoint {p : E ⟶ S} (x : E _⦋0⦌) {b : S ⟶ spaces.{u}}
    (f : Over.mk p ⟶ leftFibrationClassifierPullback b) :
    𝟙_ SSet.{u + 1} ⟶ pullback (leftFibrationClassifierPullback b).hom
      (SSet.const (p.app (op ⦋0⦌) x) : Δ[0] ⟶ S) :=
  fiberPoint x f

private abbrev reversedUnitIso : (𝟙_ SSet.{u + 1}).op ≅ (𝟙_ SSet.{u + 1}) :=
  (CartesianMonoidalCategory.isTerminalTensorUnit.isTerminalObj SSet.opFunctor).uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit

/-- Reverse a specified point of a simplicial set, including its terminal source. -/
def oppositeSimplicialPoint {K : SSet.{u + 1}} (η : 𝟙_ SSet.{u + 1} ⟶ K) :
    𝟙_ SSet.{u + 1} ⟶ K.op :=
  reversedUnitIso.inv ≫ (O).map η

set_option backward.isDefEq.respectTransparency false in
private theorem classifierFiberPoint_op {p : E ⟶ S} (x : E _⦋0⦌)
    {b : S ⟶ spaces.{u}} (f : Over.mk p ⟶ leftFibrationClassifierPullback b) :
    (O).map (leftFibrationClassifierFiberPoint x f) ≫
        (classifierFiberOpIso b (p.app (op ⦋0⦌) x)).hom =
      reversedUnitIso.hom ≫ fiberPoint (opObjEquiv.symm x) (pointedComparisonOp f) := by
  apply pullback.hom_ext
  · let e := leftFibrationClassifierOpIso b
    let q := (leftFibrationClassifierPullback b).hom
    let r := (rightFibrationClassifierPullback ((O).map b)).hom
    let c := p.app (op ⦋0⦌) x
    let P := (Δ[0] : SSet.{u + 1})
    let i : P ⟶ (leftFibrationClassifierPullback b).left := SSet.const x ≫ f.left
    let j : P ⟶ (rightFibrationClassifierPullback ((SSet.opFunctor).map b)).left := SSet.const (opObjEquiv.symm x) ≫ (pointedComparisonOp f).left
    let opS := SSet.opFunctor.{u + 1}
    have hL : leftFibrationClassifierFiberPoint x f ≫ pullback.fst q (SSet.const c) =
        stdSimplex.isTerminalObj₀.from _ ≫ i := by
      unfold leftFibrationClassifierFiberPoint fiberPoint
      exact Category.assoc _ _ _ |>.trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
    have hR : fiberPoint (opObjEquiv.symm x) (pointedComparisonOp f) ≫
        pullback.fst r (SSet.const (opObjEquiv.symm c)) =
        stdSimplex.isTerminalObj₀.from _ ≫ j := by
      unfold fiberPoint
      exact Category.assoc _ _ _ |>.trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
    have hE : (classifierFiberOpIso b c).hom ≫
        pullback.fst r (SSet.const (opObjEquiv.symm c)) =
      opS.map (pullback.fst q (SSet.const c)) ≫ e.hom.left :=
      IsPullback.isoPullback_hom_fst _
    rw [Category.assoc, hE, ← opS.map_comp_assoc, hL, Category.assoc, hR, opS.map_comp, Category.assoc]
    have h : opS.map (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 1})) ≫
        (stdSimplex.opIso.{u + 1} ⦋0⦌).hom =
      reversedUnitIso.hom ≫ stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 1}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    change opS.map (stdSimplex.isTerminalObj₀.from _) ≫ opS.map (SSet.const x ≫ f.left) ≫ e.hom.left =
      reversedUnitIso.hom ≫ stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (opObjEquiv.symm x) ≫
        opS.map f.left ≫ e.hom.left
    rw [opS.map_comp, opFunctor_map_const_vertex]
    simp only [Category.assoc, reassoc_of% h]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The Kan homotopy category's equality of maps is preserved by simplicial reversal. -/
private theorem map_op_eq_of_map_eq {X Y : SSet.{u + 1}} {a b : X ⟶ Y}
    (hab : toKanHomotopyCategory.map a = toKanHomotopyCategory.map b) :
    toKanHomotopyCategory.map ((O).map a) = toKanHomotopyCategory.map ((O).map b) := by
  let L := toKanHomotopyCategory.{u + 1}
  have : L.IsLocalization simplicialGeometricWeakEquivalences :=
    toKanHomotopyCategory_isLocalization_simplicialGeometricWeakEquivalences
  let G := SSet.opFunctor.{u + 1} ⋙ L
  have hG : simplicialGeometricWeakEquivalences.IsInvertedBy G :=
    fun _ _ f hf ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      ((simplicialGeometricWeakEquivalences_opFunctor_map_iff f).2 hf)
  let F := Localization.lift G hG L
  let e := Localization.fac G hG L
  change G.map a = G.map b
  apply (cancel_epi (e.hom.app X)).1
  rw [← e.hom.naturality, ← e.hom.naturality]
  exact congrArg (fun k ↦ F.map k ≫ e.hom.app Y) hab

set_option backward.isDefEq.respectTransparency false in
private theorem classifierValuePoint_op {p : E ⟶ S} (x : E _⦋0⦌)
    {b : S ⟶ spaces.{u}} (f : Over.mk p ⟶ leftFibrationClassifierPullback b) :
    leftFibrationClassifierValuePoint x f ≫
        (leftClassifierValueOpIso b (p.app (op ⦋0⦌) x)).inv =
      rightFibrationClassifierValuePoint (opObjEquiv.symm x) (pointedComparisonOp f) := by
  let c := p.app (op ⦋0⦌) x
  let h := coherentCovariantSpacesLabel_op_vertex b c
  have hh {a a' : coherentOppositeSpaces.{u}} (e : a = a') :
      eqToHom (congrArg oppositePointHom e) ≫ (coherentPointedRepresentableValueIso a').hom ≫
        (eqToIso (congrArg oppositeValue e)).inv = (coherentPointedRepresentableValueIso a).hom := by
    subst a'
    simp
  let η := rightFibrationClassifierPoint (opObjEquiv.symm x) (pointedComparisonOp f)
  have he := congrArg (fun k ↦ η ≫ k) (hh h)
  unfold leftFibrationClassifierValuePoint leftFibrationClassifierPoint leftClassifierValueOpIso
    rightFibrationClassifierValuePoint
  simp only [Category.assoc]
  with_unfolding_all exact he

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the selected point uses the component of the original total-space
vertex. The equality compares both points in the original strict fiber. -/
theorem leftFibrationClassifierValuePoint_comp_fiberComparison {p : E ⟶ S} (x : E _⦋0⦌)
    {b : S ⟶ spaces.{u}} (f : Over.mk p ⟶ leftFibrationClassifierPullback b) :
    toKanHomotopyCategory.map (oppositeSimplicialPoint (leftFibrationClassifierValuePoint x f) ≫
      leftFibrationClassifierFiberComparison b (p.app (op ⦋0⦌) x)) =
    toKanHomotopyCategory.map (leftFibrationClassifierFiberPoint x f) := by
  let c := p.app (op ⦋0⦌) x
  let e := classifierFiberOpIso b c
  let k := opFunctorCompOpFunctorIso.{u + 1}
  have h := rightFibrationClassifierValuePoint_comp_fiberComparison
    (opObjEquiv.symm x) (pointedComparisonOp f)
  change toKanHomotopyCategory.map (_ ≫
      rightFibrationClassifierFiberComparison ((O).map b) (opObjEquiv.symm c)) =
    toKanHomotopyCategory.map (fiberPoint (opObjEquiv.symm x) (pointedComparisonOp f)) at h
  have h' := map_op_eq_of_map_eq h
  let opS := SSet.opFunctor.{u + 1}
  let t := reversedUnitIso.{u}
  let Q := pullback (leftFibrationClassifierPullback b).hom (SSet.const c : Δ[0] ⟶ S)
  let w := leftFibrationClassifierFiberPoint x f
  let z : 𝟙_ SSet.{u + 1} ⟶ pullback (rightFibrationClassifierPullback (opS.map b)).hom
      (SSet.const (opObjEquiv.symm c) : Δ[0] ⟶ S.op) :=
    fiberPoint (opObjEquiv.symm x) (pointedComparisonOp f)
  have hz₀ : opS.map w ≫ e.hom = t.hom ≫ z := classifierFiberPoint_op x f
  have hz : z = t.inv ≫ opS.map w ≫ e.hom :=
    (t.inv_hom_id_assoc z).symm.trans (congrArg (t.inv ≫ ·) hz₀.symm)
  have hzz : t.inv ≫ opS.map z ≫ opS.map e.inv ≫ (k.app Q).hom = w := by
    rw [hz, opS.map_comp, opS.map_comp]
    have hIso : opS.map e.hom ≫ opS.map e.inv = 𝟙 _ := by rw [← opS.map_comp, e.hom_inv_id, opS.map_id]
    simp only [Category.assoc]
    rw [reassoc_of% hIso]
    have hNat : opS.map (opS.map w) ≫ (k.app Q).hom = (k.app _).hom ≫ w :=
      k.hom.naturality w
    rw [hNat]
    have hTerm : t.inv ≫ opS.map t.inv ≫ (k.app _).hom = 𝟙 _ :=
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    have hApply := congrArg (· ≫ w) hTerm
    simp only [Category.assoc, Category.id_comp] at hApply
    with_unfolding_all exact hApply
  let L := toKanHomotopyCategory.{u + 1}
  let d := rightFibrationClassifierFiberComparison (opS.map b) (opObjEquiv.symm c)
  have hel : oppositeSimplicialPoint (leftFibrationClassifierValuePoint x f) ≫
      leftFibrationClassifierFiberComparison b c =
    t.inv ≫ opS.map (rightFibrationClassifierValuePoint (opObjEquiv.symm x) (pointedComparisonOp f) ≫ d) ≫
      opS.map e.inv ≫ (k.app Q).hom := by
    unfold oppositeSimplicialPoint leftFibrationClassifierFiberComparison
    simp only [Category.assoc]
    rw [← opS.map_comp_assoc, ← Category.assoc (leftFibrationClassifierValuePoint x f),
      classifierValuePoint_op]
  rw [hel, L.map_comp, L.map_comp, h', ← L.map_comp, ← L.map_comp, hzz]

set_option backward.isDefEq.respectTransparency false in
private theorem leftClassifierMap_isIso_iff {p : E ⟶ S} (x : E _⦋0⦌)
    {b : S ⟶ spaces.{u}} (f : Over.mk p ⟶ leftFibrationClassifierPullback b) (s : S _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map
        (rightFibrationClassifierRepresentingMap (opObjEquiv.symm x) (pointedComparisonOp f)
          (opObjEquiv.symm s))) ↔
      IsIso (toKanHomotopyCategory.map (leftFibrationClassifierCorepresentingMap x f s)) := by
  rw [← isIso_comp_right_iff
      (toKanHomotopyCategory.map (rightFibrationClassifierRepresentingMap _ _ _))
      (toKanHomotopyCategory.map (leftClassifierValueOpIso b s).hom),
    ← Functor.map_comp, leftClassifierMap_op, Functor.map_comp, isIso_comp_left_iff]

/-- **HTT Remark 4.4.4.7.** For the actual covariant classifier of the original left
fibration, corepresentability at the selected component, initiality of the supplied
vertex, and covariant equivalence of its original inclusion are equivalent. -/
theorem corepresentableLeftFibration_tfae_of_categoricalEquivalence [S.Quasicategory]
    (p : E ⟶ S) (hp : leftFibrations p) (x : E _⦋0⦌) (b : S ⟶ spaces.{u})
    (f : Over.mk p ⟶ leftFibrationClassifierPullback b)
    (hf : SimplicialMap.IsCategoricalEquivalence f.left) :
    List.TFAE [∀ s : S _⦋0⦌,
        IsIso (toKanHomotopyCategory.map (leftFibrationClassifierCorepresentingMap x f s)),
      SimplicialMap.IsHInitial x, covariantHEquivalences S (leftFibrationPointInclusion p x)] := by
  let : S.op.Quasicategory := quasicategory_op
  let g := leftFibrationClassifierComparisonOp f
  have h := representableRightFibration_ambient_tfae_of_categoricalEquivalence ((O).map p)
    ((leftFibrations_iff_op_rightFibrations p).1 hp) (opObjEquiv.symm x) ((O).map b) g
    (leftFibrationClassifierComparisonOp_categoricalEquivalence f hf)
  have hg : g ≫ (rightFibrationAmbientClassifierIso ((O).map b)).hom = pointedComparisonOp f := by
    simp only [g, leftFibrationClassifierComparisonOp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [hg] at h
  have h₁ : (∀ s : S.op _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (rightFibrationClassifierRepresentingMap (opObjEquiv.symm x) (pointedComparisonOp f) s))) ↔
      ∀ s : S _⦋0⦌,
        IsIso (toKanHomotopyCategory.map (leftFibrationClassifierCorepresentingMap x f s)) := by
    constructor
    · exact fun h s ↦ (leftClassifierMap_isIso_iff x f s).1 (h (opObjEquiv.symm s))
    · intro h t
      obtain ⟨s, rfl⟩ := (opObjEquiv (X := S)).symm.surjective t
      exact (leftClassifierMap_isIso_iff x f s).2 (h s)
  have h₂ := SimplicialMap.isHInitial_iff_isHFinal_op x
  have h₃ := contravariantHEquivalences_op_pointInclusion_iff p x
  tfae_have 1 ↔ 2 := h₁.symm.trans ((h.out 1 2).trans h₂.symm)
  tfae_have 2 ↔ 3 := h₂.trans ((h.out 2 3).trans h₃)
  tfae_finish

end Classifier

end
end HigherToposTheory
