module

import HigherToposTheory.Chapter1.LocalizedKanMaps

import all HigherToposTheory.Chapter4.PointedEvaluationTriangles
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
public import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies

/-!
# Endpoint transport in the strict Yoneda section comparison

The actual prism for the section map of [HTT Proposition 5.1.3.1,
printed p. 320](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=338)
and the enriched evaluation triangle have a common cylinder parameter.
The comparison reduces transport to evaluation at the point obtained
by classifying the literal identity of the original strict representable.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

private def evaluationTriangleParameter {T : SSet.{u+1}} (X Y : KanCat.{u})
    (w : T ⟶ liftedKan X) (f : T ⟶ liftedHom X Y) :
    CylinderFamilyTriangle (w ≫ liftedSpaceToCylinder X) (f ≫ pointedRightCylinder X Y)
      (lift w f ≫ liftedKanEvaluation X Y ≫ liftedSpaceToCylinder Y) := by
  let e := pointedEvaluationTriangle X Y
  refine ⟨(lift w f ▷ Δ[2]) ≫ e.triangle, ?_, ?_, ?_⟩
  · rw [← Category.assoc, whisker_exchange, Category.assoc, e.edge₀₁,
      ← cylinderFamilyPrism_precomp, lift_fst_assoc]
  · rw [← Category.assoc, whisker_exchange, Category.assoc, e.edge₁₂,
      ← cylinderFamilyPrism_precomp, lift_snd_assoc]
  · rw [← Category.assoc, whisker_exchange, Category.assoc, e.edge₀₂,
      ← cylinderFamilyPrism_precomp]

set_option backward.isDefEq.respectTransparency false in
private theorem literalPointedPrismEndpoint {T : SSet.{u+1}} (X Y : KanCat.{u})
    (w : T ⟶ liftedKan X) (f : T ⟶ liftedHom X Y)
    (l : T ⊗ Δ[1] ⟶ simplicialUndercategory onePointSpaceVertex.{u})
    (hl : l ≫ pointedSpacesProjection = cylinderFamilyPrism (f ≫ pointedRightCylinder X Y))
    (a : T ⟶ pointedSpaceFiber (spaces.ofKan X)) (b : T ⟶ pointedSpaceFiber (spaces.ofKan Y))
    (ha : SSet.ι₀ ≫ l = a ≫ pullback.snd _ _)
    (hb : SSet.ι₁ ≫ l = b ≫ pullback.snd _ _)
    (H : SSet.Homotopy (a ≫ pointedFiberToCylinder X) (w ≫ liftedSpaceToCylinder X)) :
    Nonempty (SSet.Homotopy (b ≫ pointedFiberToCylinder Y)
      (lift w f ≫ liftedKanEvaluation X Y ≫ liftedSpaceToCylinder Y)) := by
  let e := evaluationTriangleParameter X Y w f
  apply e.homotopy_endpoint (l ≫ pointedSpacesToFixedSourceArrows) _ _ _ _ _ H
  · rw [Category.assoc, pointedSpacesToFixedSourceArrows_target, hl]
  · rw [← Category.assoc, ha]
    simp only [Category.assoc, cylinderToFixedSource]
    rw [pointedFiberToCylinder_fixedSource]
  · rw [← Category.assoc, hb]
    simp only [Category.assoc, cylinderToFixedSource]
    rw [pointedFiberToCylinder_fixedSource]

local notation "N" => simplicialNerveFunctor
local notation "q" => pointedSpacesProjection

variable {A : SSet.{u}} (x y : A _⦋0⦌)

private abbrev D (A : SSet.{u}) := coherentYonedaLift (realizationSingularCategory A)
private abbrev X := (printedYonedaEvaluationLabel x).obj (printedYonedaObject x)
private abbrev Y := (printedYonedaEvaluationLabel x).obj (printedYonedaObject y)
private abbrev d (x : A _⦋0⦌) := coherentYonedaLiftObject (printedYonedaObject x)
private abbrev z (x : A _⦋0⦌) := (coherentNerveVertexEquiv (D A)).symm (d x)

private def covariantBase (A : SSet.{u}) :
    (SSet.uliftFunctor.{u+1,u}).obj A ⟶ (N).obj (D A) :=
  (SSet.uliftFunctor.{u+1,u}).map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
    (coherentYonedaLiftNerveIso (realizationSingularCategory A)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem covariantBase_vertex (x : A _⦋0⦌) :
    (covariantBase A).app (op ⦋0⦌) (ULift.up x) = z x := by
  apply (coherentNerveVertexEquiv (D A)).injective
  change (coherentNerveVertexEquiv (D A))
      ((coherentYonedaLiftNerveIso (realizationSingularCategory A)).hom.app (op ⦋0⦌)
        (ULift.up ((topologicalCoherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) x))) =
    (coherentNerveVertexEquiv (D A)) (z x)
  rw [coherentYonedaLiftNerveIso_vertex, printedYonedaObject_unit, z, Equiv.apply_symm_apply]

private abbrev R := rightMappingSpace (C := (SSet.uliftFunctor.{u+1,u}).obj A) (ULift.up x) (ULift.up y)
private abbrev Z := cylinderMappingFiber (z x) (z y)

private def originalCylinderChart : R x y ⟶ Z x y :=
  rightMappingSpaceMap (covariantBase A) _ _ ≫
    eqToHom (by rw [covariantBase_vertex x, covariantBase_vertex y]) ≫
      rightMappingSpaceCylinderInclusion _ _

private abbrev evalLabel := liftLabel (printedYonedaEvaluationLabel x)

private def evaluatedCoherentLabel : (N).obj (D A) ⟶ spaces.{u} :=
  (N).map (evalLabel x) ≫ (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat).hom

set_option backward.isDefEq.respectTransparency false in
private theorem covariantBase_evalLabel :
    covariantBase A ≫ evaluatedCoherentLabel x =
      (SSet.uliftFunctor.{u+1,u}).map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel x) := by
  unfold covariantBase evaluatedCoherentLabel
  rw [Category.assoc, liftedSimplicialNerveMap_transport]

set_option backward.isDefEq.respectTransparency false in
private theorem originalCylinderChart_projection :
    cylinderFamilyPrism (originalCylinderChart x y) ≫ evaluatedCoherentLabel x =
      (rightMappingSpaceMap (printedYonedaEmbedding A) _ _ ▷ Δ[1]) ≫
        printedYonedaPrismAtIdentity x y ≫ q := by
  symm
  have h := printedYonedaPrismAtIdentity_originalMap x y (𝟙 (R x y))
  simp only [Category.id_comp] at h
  have hc := cylinderFamilyPrism_rightMappingMapTo (𝟙 (R x y)) (covariantBase A)
    (covariantBase_vertex x) (covariantBase_vertex y)
  simp only [Category.id_comp] at hc
  rw [h, originalCylinderChart, hc, Category.assoc, covariantBase_evalLabel]

private def enrichedCylinderChart : (SSet.uliftFunctor.{u+1,u}).obj
    (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y) ⟶ Z x y :=
  coherentHomToRightMapping (d x) (d y) ≫ rightMappingSpaceCylinderInclusion _ _

private def enrichedEvaluationHom : (SSet.uliftFunctor.{u+1,u}).obj
    (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y) ⟶ liftedHom (X x) (Y x y) :=
  (SSet.uliftFunctor.{u+1,u}).map (printedYonedaEvaluationOnHom x (printedYonedaObject y))

set_option backward.isDefEq.respectTransparency false in
private theorem enrichedCylinderChart_projection :
    cylinderFamilyPrism (enrichedCylinderChart x y) ≫ evaluatedCoherentLabel x =
      cylinderFamilyPrism (enrichedEvaluationHom x y ≫ pointedRightCylinder (X x) (Y x y)) := by
  rw [enrichedCylinderChart, ← coherentHomCylinder, evaluatedCoherentLabel, ← Category.assoc,
    ← coherentHomCylinder_naturality (evalLabel x), Category.assoc,
    ← spacesRightCylinder_eq, ← cylinderFamilyPrism_precomp]
  congr 1

private theorem originalCylinderChart_geometric [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (originalCylinderChart x y) := by
  let _ : ((SSet.uliftFunctor.{u+1,u}).obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let _ : ((N).obj (D A)).Quasicategory := nerve_quasicategory_of_locallyKan _
    (fun a b ↦ (kanComplex_ulift_iff _).2 (rsKan A a.down b.down))
  have he : SSet.categoricalEquivalences (covariantBase A) :=
    SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_uliftFunctor_map
        (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences)
      (MorphismProperty.of_isIso _ _)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (geometric_rightMap_of_categorical _ he _ _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) (geometric_rightCylinder _ _))

private theorem enrichedCylinderChart_geometric :
    simplicialGeometricWeakEquivalences (enrichedCylinderChart x y) := by
  let _ : ((N).obj (D A)).Quasicategory := nerve_quasicategory_of_locallyKan _
    (fun a b ↦ (kanComplex_ulift_iff _).2 (rsKan A a.down b.down))
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (coherentHomToRightMapping_geometric _ _ ((kanComplex_ulift_iff _).2 (rsKan A _ _)))
    (geometric_rightCylinder _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem evaluatedCoherentLabel_vertex :
    (evaluatedCoherentLabel x).app (op ⦋0⦌) (z y) = spaces.ofKan (Y x y) := by
  change (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat).hom.app (op ⦋0⦌)
      (((N).map (evalLabel x)).app (op ⦋0⦌) (z y)) = _
  rw [z, nerveMap_vertex_of_object]
  exact simplicialNerveEnrichmentULiftIso_ofObjects KanCat (Y x y)

set_option backward.isDefEq.respectTransparency false in
private theorem printedValue_vertex :
    (printedYonedaPresheaf y).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) =
      spaces.ofKan (Y x y) := by
  let j := printedYonedaEmbedding A
  let ev := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  have h := (printedYonedaEmbedding_evaluation x).trans (covariantBase_evalLabel x).symm
  have he := congrArg (fun (k : _ ⟶ spaces.{u}) ↦ k.app (op ⦋0⦌) (ULift.up y)) h
  change ev.app (op ⦋0⦌) (printedYonedaVertex y) =
    (evaluatedCoherentLabel x).app (op ⦋0⦌) ((covariantBase A).app (op ⦋0⦌) (ULift.up y)) at he
  rw [printedYonedaPresheaf_asVertex, eval_functionSpaceVertex, covariantBase_vertex,
    evaluatedCoherentLabel_vertex] at he
  exact he

private def valueFiberSymmChart :
    printedYonedaValueFiber x y ≅ pointedSpaceFiber (spaces.ofKan (Y x y)) :=
  eqToIso (congrArg (fun b : spaces.{u} _⦋0⦌ ↦ pullback q (SSet.const (X := Δ[0]) b))
    (printedValue_vertex x y)) ≪≫ pullbackSymmetry _ _

private theorem valueFiberSymmChart_snd :
    (valueFiberSymmChart x y).hom ≫ pullback.snd _ _ = pullback.fst _ _ := by
  simp only [valueFiberSymmChart, Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd,
    eqToIso.hom]
  exact pullback_fst_after_point_cast _ (congrArg (SSet.const (X := Δ[0])) (printedValue_vertex x y))

private abbrev literalClassifiedPoint : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
  printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x ≫
    pullback.fst q (printedYonedaPresheaf x)

set_option backward.isDefEq.respectTransparency false in
private theorem literalClassifiedPoint_base :
    literalClassifiedPoint x ≫ q = SSet.const (spaces.ofKan (X x)) := by
  rw [Category.assoc, Category.assoc, pullback.condition,
    ← Category.assoc (printedYonedaStrictToPullback x), printedYonedaStrictToPullback_projection,
    printedYonedaStrictIdentity_target, printedValue_vertex]

private def literalClassifiedSource :
    (Δ[0] : SSet.{u+1}) ⟶ pointedSpaceFiber (spaces.ofKan (X x)) :=
  pullback.lift (𝟙 _) (literalClassifiedPoint x)
    (by rw [Category.id_comp, literalClassifiedPoint_base])

private def modelPrism : Z x y ⊗ Δ[1] ⟶ spaces.{u} :=
  cylinderFamilyPrism (𝟙 (Z x y)) ≫ evaluatedCoherentLabel x

private theorem modelPrism_zero :
    SSet.ι₀ ≫ modelPrism x y = SSet.const (spaces.ofKan (X x)) := by
  rw [modelPrism, ← Category.assoc, cylinderFamilyPrism_zero,
    SSet.const_comp, evaluatedCoherentLabel_vertex]

private theorem modelPrism_one :
    SSet.ι₁ ≫ modelPrism x y = SSet.const (spaces.ofKan (Y x y)) := by
  rw [modelPrism, ← Category.assoc, cylinderFamilyPrism_one,
    SSet.const_comp, evaluatedCoherentLabel_vertex]

private theorem exists_model_lift :
    ∃ l : Z x y ⊗ Δ[1] ⟶ simplicialUndercategory onePointSpaceVertex.{u},
      l ≫ q = modelPrism x y ∧
      SSet.ι₀ ≫ l = SSet.const (SSet.yonedaEquiv (literalClassifiedPoint x)) := by
  let v : Z x y ⟶ _ := SSet.const (SSet.yonedaEquiv (literalClassifiedPoint x))
  have h : v ≫ q = SSet.ι₀ ≫ modelPrism x y := by
    rw [modelPrism_zero, SSet.const_comp, ← SSet.yonedaEquiv_comp,
      literalClassifiedPoint_base, SSet.yonedaEquiv_const]
  let sq : CommSq v SSet.ι₀ q (modelPrism x y) := ⟨h⟩
  have hl := leftAnodyneExtensions_initialCylinderEndpoint (Z x y) _ leftFibrations_pointedSpacesProjection
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_right, l.fac_left⟩

private def modelLift := (exists_model_lift x y).choose

private theorem modelLift_projection : modelLift x y ≫ q = modelPrism x y :=
  (exists_model_lift x y).choose_spec.1

private theorem modelLift_initial :
    SSet.ι₀ ≫ modelLift x y = SSet.const (SSet.yonedaEquiv (literalClassifiedPoint x)) :=
  (exists_model_lift x y).choose_spec.2

private def modelEndpoint : Z x y ⟶ pointedSpaceFiber (spaces.ofKan (Y x y)) :=
  prismFiberEndpoint (modelLift x y) (by rw [modelLift_projection, modelPrism_one]) ≫ (pullbackSymmetry _ _).hom

private theorem modelEndpoint_snd :
    modelEndpoint x y ≫ pullback.snd _ _ = SSet.ι₁ ≫ modelLift x y := by
  rw [modelEndpoint, Category.assoc, pullbackSymmetry_hom_comp_snd, prismFiberEndpoint, pullback.lift_fst]

private theorem modelLift_parameter_projection {T : SSet.{u+1}} (k : T ⟶ Z x y) :
    (k ▷ Δ[1]) ≫ modelLift x y ≫ q = cylinderFamilyPrism k ≫ evaluatedCoherentLabel x := by
  rw [modelLift_projection, modelPrism, ← Category.assoc, ← cylinderFamilyPrism_precomp, Category.comp_id]

private abbrev originalRightMap := rightMappingSpaceMap (printedYonedaEmbedding A) (ULift.up x) (ULift.up y)

private def originalEndpoint : R x y ⟶ pointedSpaceFiber (spaces.ofKan (Y x y)) :=
  originalRightMap x y ≫ printedYonedaRightMappingToSections x y ≫
    printedYonedaSectionIdentityEvaluation x y ≫ (valueFiberSymmChart x y).hom

set_option backward.isDefEq.respectTransparency false in
private theorem originalEndpoint_agrees_with_model :
    Nonempty (SSet.Homotopy (originalCylinderChart x y ≫ modelEndpoint x y) (originalEndpoint x y)) := by
  let k := originalCylinderChart x y
  let t := originalRightMap x y
  let w := (SSet.const (X := Δ[0]) ((printedYonedaPresheaf y).app (op ⦋0⦌)
    (printedYonedaEvaluationVertex x)))
  let l := (k ▷ Δ[1]) ≫ modelLift x y
  have hl : l ≫ q = (t ▷ Δ[1]) ≫ printedYonedaPrismAtIdentity x y ≫ q := by
    rw [show l ≫ q = (k ▷ Δ[1]) ≫ modelLift x y ≫ q from Category.assoc _ _ _,
      modelLift_parameter_projection, originalCylinderChart_projection]
  have h₀ : SSet.ι₀ ≫ l = t ≫ SSet.ι₀ ≫ printedYonedaPrismAtIdentity x y := by
    change SSet.ι₀ ≫ (k ▷ Δ[1]) ≫ modelLift x y = _
    rw [SSet.ι₀_comp_assoc, modelLift_initial, printedYonedaPrismAtIdentity_initial, SSet.comp_const, SSet.comp_const]
    simp only [literalClassifiedPoint, Category.assoc]
  let b : R x y ⟶ printedYonedaValueFiber x y := (k ≫ modelEndpoint x y) ≫ (valueFiberSymmChart x y).inv
  have hb : SSet.ι₁ ≫ l = b ≫ pullback.fst q w := by
    change SSet.ι₁ ≫ (k ▷ Δ[1]) ≫ modelLift x y = _
    dsimp only [b]
    rw [SSet.ι₁_comp_assoc, ← valueFiberSymmChart_snd x y]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, modelEndpoint_snd]
  obtain ⟨H⟩ := printedYonedaPrismAtIdentity_homotopic x y t l hl h₀ b hb
  have h := KanHomotopyCategory.homotopy_postcomp H (valueFiberSymmChart x y).hom
  simpa only [b, Category.assoc, Iso.inv_hom_id, Category.comp_id, k, t, originalEndpoint] using h

private abbrev H (x y : A _⦋0⦌) := (SSet.uliftFunctor.{u+1,u}).obj
  (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y)

private abbrev liftedIdentity (x : A _⦋0⦌) : (liftedKan (X x)) _⦋0⦌ :=
  ULift.up (printedYonedaIdentity x)

private theorem liftEvaluatedHom {P Q T : SSet.{u}} (p : P _⦋0⦌)
    (f : T ⟶ (ihom P).obj Q) :
    lift (SSet.const (ULift.up p)) ((SSet.uliftFunctor.{u+1,u}).map f) ≫
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} P ((ihom P).obj Q) ≫
      (SSet.uliftFunctor.{u+1,u}).map ((ihom.ev P).app Q) =
    (SSet.uliftFunctor.{u+1,u}).map (f ≫ evalAtVertex p Q) := by
  rw [comp_evalAtVertex, uncurry_eq, ← Category.assoc (lift (SSet.const p) (𝟙 T)),
    CategoryTheory.Functor.map_comp]
  simp only [lift_whiskerLeft, Category.id_comp]
  rw [← Category.assoc]
  apply congrArg (· ≫ (SSet.uliftFunctor.{u+1,u}).map ((ihom.ev P).app Q))
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _).app d
    ⟨(SSet.const (ULift.up p)).app d a, ULift.up (f.app d a.down)⟩ =
    ULift.up ((SSet.const p).app d a.down, f.app d a.down)
  exact liftedProduct_apply _ _

set_option backward.isDefEq.respectTransparency false in
private theorem enrichedEvaluation_identity :
    lift (SSet.const (liftedIdentity x) : H x y ⟶ _) (enrichedEvaluationHom x y) ≫
      liftedKanEvaluation (X x) (Y x y) = 𝟙 (H x y) := by
  have h := congrArg (SSet.uliftFunctor.{u+1,u}).map
    (printedYonedaEvaluationLabel_identity x (printedYonedaObject y))
  rw [CategoryTheory.Functor.map_id] at h
  exact (liftEvaluatedHom (printedYonedaIdentity x) (printedYonedaEvaluationOnHom x (printedYonedaObject y))).trans h

/-- The literal identity in the original strict representable, classified
and mapped into the cylinder for points of the endomorphism space. -/
public def printedYonedaLiteralIdentityCylinder :
    (Δ[0] : SSet.{u+1}) ⟶ cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan ((printedYonedaEvaluationLabel x).obj (printedYonedaObject x))) :=
  literalClassifiedSource x ≫ pointedFiberToCylinder (X x)

/-- The enriched identity, mapped into the same cylinder for points of the
endomorphism space. -/
public def printedYonedaEnrichedIdentityCylinder :
    (Δ[0] : SSet.{u+1}) ⟶ cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan ((printedYonedaEvaluationLabel x).obj (printedYonedaObject x))) :=
  SSet.const (liftedIdentity x) ≫ liftedSpaceToCylinder (X x)

private theorem geometric_toPoint {P Q : SSet.{u+1}} (f : P ⟶ Q)
    (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from P) ↔
      simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from Q) := by
  have h := stdSimplex.isTerminalObj₀.hom_ext (f ≫ stdSimplex.isTerminalObj₀.from Q)
    (stdSimplex.isTerminalObj₀.from P)
  rw [← h]
  exact ⟨fun hg ↦ simplicialGeometricWeakEquivalences.of_precomp _ _ hf hg,
    fun hg ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ hf hg⟩

/-- A terminal original endomorphism right mapping space makes the two
identity points homotopic in the cylinder of the actual classifier value. -/
public theorem printedYonedaLiteralIdentityCylinder_homotopy_of_terminal [A.Quasicategory]
    (ht : IsTerminal (rightMappingSpace (C := (SSet.uliftFunctor.{u+1,u}).obj A)
      (ULift.up x) (ULift.up x))) :
    Nonempty (SSet.Homotopy (printedYonedaLiteralIdentityCylinder x)
      (printedYonedaEnrichedIdentityCylinder x)) := by
  have h₁ : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (R x x)) :=
    MorphismProperty.of_isIso _ (ht.uniqueUpToIso stdSimplex.isTerminalObj₀).hom
  have h₂ := (geometric_toPoint _ (originalCylinderChart_geometric x x)).1 h₁
  have h₃ := (geometric_toPoint _ (enrichedCylinderChart_geometric x x)).2 h₂
  have h₄ := (geometric_toPoint _ (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (liftedSpaceToCylinder_inverse (X x)))).1 h₃
  let _ := cylinderMappingFiber_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan (X x))
  apply (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
  have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h₄
  apply (cancel_mono (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from
    (cylinderMappingFiber (spaces.ofKan onePointSpace) (spaces.ofKan (X x)))))).1
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.hom_ext _ _)

private abbrev point01 (T : SSet.{u+1}) : T ⟶ (Δ[0] : SSet.{u+1}) := stdSimplex.isTerminalObj₀.from T

set_option backward.isDefEq.respectTransparency false in
private theorem modelEndpoint_enriched
    (H₀ : SSet.Homotopy
      (literalClassifiedSource x ≫ pointedFiberToCylinder (X x))
      ((SSet.const (liftedIdentity x) : (Δ[0] : SSet.{u+1}) ⟶ _) ≫ liftedSpaceToCylinder (X x))) :
    Nonempty (SSet.Homotopy
      (enrichedCylinderChart x y ≫ modelEndpoint x y ≫ pointedFiberToCylinder (Y x y))
      (liftedSpaceToCylinder (Y x y))) := by
  let k := enrichedCylinderChart x y
  let l := (k ▷ Δ[1]) ≫ modelLift x y
  let a := point01 (H x y) ≫ literalClassifiedSource x
  let b := k ≫ modelEndpoint x y
  have hl : l ≫ q = cylinderFamilyPrism (enrichedEvaluationHom x y ≫ pointedRightCylinder (X x) (Y x y)) := by
    rw [show l ≫ q = (k ▷ Δ[1]) ≫ modelLift x y ≫ q from Category.assoc _ _ _,
      modelLift_parameter_projection, enrichedCylinderChart_projection]
  have ha : SSet.ι₀ ≫ l = a ≫ pullback.snd _ _ := by
    change SSet.ι₀ ≫ (k ▷ Δ[1]) ≫ modelLift x y = _
    dsimp only [a]
    rw [SSet.ι₀_comp_assoc, modelLift_initial, SSet.comp_const, Category.assoc,
      literalClassifiedSource, pullback.lift_snd]
    calc
      _ = point01 (H x y) ≫ SSet.const (SSet.yonedaEquiv (literalClassifiedPoint x)) :=
        (SSet.comp_const _ _).symm
      _ = _ := congrArg (point01 (H x y) ≫ ·) (by
        apply SSet.yonedaEquiv.injective
        exact SSet.yonedaEquiv_const _)
  have hb : SSet.ι₁ ≫ l = b ≫ pullback.snd _ _ := by
    change SSet.ι₁ ≫ (k ▷ Δ[1]) ≫ modelLift x y = (k ≫ modelEndpoint x y) ≫ pullback.snd _ _
    rw [SSet.ι₁_comp_assoc, Category.assoc, modelEndpoint_snd]
  obtain ⟨h⟩ := KanHomotopyCategory.homotopy_precomp (point01 (H x y)) H₀
  have h' : SSet.Homotopy (a ≫ pointedFiberToCylinder (X x))
      ((SSet.const (liftedIdentity x) : H x y ⟶ _) ≫ liftedSpaceToCylinder (X x)) := by
    have hc : (point01 (H x y)) ≫ (SSet.const (liftedIdentity x) : (Δ[0] : SSet.{u+1}) ⟶ _) =
        (SSet.const (liftedIdentity x) : H x y ⟶ _) := SSet.comp_const _ _
    rw [← hc]
    simpa only [a, Category.assoc] using h
  have h'' := literalPointedPrismEndpoint (X x) (Y x y)
    (SSet.const (liftedIdentity x)) (enrichedEvaluationHom x y) l hl a b ha hb h'
  rw [← Category.assoc, enrichedEvaluation_identity, Category.id_comp] at h''
  simpa only [b, k, Category.assoc] using h''

private abbrev localize : SSet.{u+1} ⥤ KanHomotopyCategory.{u+1} := toKanHomotopyCategory

private theorem geometric_pointedFiberToCylinder (K : KanCat.{u}) :
    simplicialGeometricWeakEquivalences (pointedFiberToCylinder K) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse (pointedFiberToCylinder_inverse K)

private theorem geometric_liftedSpaceToCylinder (K : KanCat.{u}) :
    simplicialGeometricWeakEquivalences (liftedSpaceToCylinder K) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToCylinder_inverse K)

/-- The original right mapping space compares with the original classifier
value through the common coherent cylinder and the enriched Hom. -/
public def printedYonedaOriginalRightMappingValueComparison :
    toKanHomotopyCategory.obj (rightMappingSpace
      (C := (SSet.uliftFunctor.{u+1,u}).obj A) (ULift.up x) (ULift.up y)) ⟶
      toKanHomotopyCategory.obj (printedYonedaValueFiber x y) := by
  haveI : IsIso (localize.map (enrichedCylinderChart x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (enrichedCylinderChart_geometric x y)
  haveI : IsIso (localize.map (pointedFiberToCylinder (Y x y))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometric_pointedFiberToCylinder (Y x y))
  exact localize.map (originalCylinderChart x y) ≫ inv (localize.map (enrichedCylinderChart x y)) ≫
    localize.map (liftedSpaceToCylinder (Y x y)) ≫ inv (localize.map (pointedFiberToCylinder (Y x y))) ≫
    localize.map (valueFiberSymmChart x y).inv

set_option linter.style.haveILetI false in
set_option maxHeartbeats 700000 in
private theorem originalRightMappingValueComparison_isIso [A.Quasicategory] :
    IsIso (printedYonedaOriginalRightMappingValueComparison x y) := by
  haveI : IsIso (localize.map (originalCylinderChart x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (originalCylinderChart_geometric x y)
  have hLift : IsIso (localize.map (liftedSpaceToCylinder (Y x y))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometric_liftedSpaceToCylinder (Y x y))
  haveI : IsIso (localize.map (enrichedCylinderChart x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (enrichedCylinderChart_geometric x y)
  haveI : IsIso (localize.map (pointedFiberToCylinder (Y x y))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometric_pointedFiberToCylinder (Y x y))
  unfold printedYonedaOriginalRightMappingValueComparison
  exact (asIso (localize.map (originalCylinderChart x y)) ≪≫
    (asIso (localize.map (enrichedCylinderChart x y))).symm ≪≫
    @asIso _ _ _ _ (localize.map (liftedSpaceToCylinder (Y x y))) hLift ≪≫
    (asIso (localize.map (pointedFiberToCylinder (Y x y)))).symm ≪≫
    (localize.mapIso (valueFiberSymmChart x y)).symm).isIso_hom

private theorem compareEndpointClass {C : Type*} [Category* C] {R H Z P F E : C}
    (c : R ⟶ Z) (d : H ⟶ Z) [IsIso d] (m : Z ⟶ P)
    (t : P ⟶ E) [IsIso t] (j : H ⟶ E) (v : F ≅ P) (f : R ⟶ F)
    (hc : c ≫ m = f ≫ v.hom) (hd : d ≫ m ≫ t = j) :
    f = c ≫ inv d ≫ j ≫ inv t ≫ v.inv := by
  have hm : m ≫ t = inv d ≫ j := by
    rw [← cancel_epi d, IsIso.hom_inv_id_assoc]
    exact hd
  rw [← reassoc_of% hm]
  simp only [IsIso.hom_inv_id_assoc]
  rw [← Category.assoc c, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem originalEndpointClass :
    localize.map (originalEndpoint x y) =
      localize.map (originalRightMap x y ≫ printedYonedaRightMappingToSections x y ≫
        printedYonedaSectionIdentityEvaluation x y) ≫ localize.map (valueFiberSymmChart x y).hom :=
  by
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg localize.map (by simp only [originalEndpoint, Category.assoc])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- At the literal original identity, agreement of the two starting points
implies agreement of the evaluated chosen lift with the original mapping
comparison in the Kan homotopy category. -/
public theorem printedYonedaRightMappingToSections_value_comparison_of_identity
    (H₀ : SSet.Homotopy (printedYonedaLiteralIdentityCylinder x)
      (printedYonedaEnrichedIdentityCylinder x)) :
    toKanHomotopyCategory.map (rightMappingSpaceMap (printedYonedaEmbedding A) (ULift.up x) (ULift.up y) ≫
      printedYonedaRightMappingToSections x y ≫
      printedYonedaSectionIdentityEvaluation x y) = printedYonedaOriginalRightMappingValueComparison x y := by
  let c := localize.map (originalCylinderChart x y)
  let d := localize.map (enrichedCylinderChart x y)
  let m := localize.map (modelEndpoint x y)
  let t := localize.map (pointedFiberToCylinder (Y x y))
  let j := localize.map (liftedSpaceToCylinder (Y x y))
  let v := localize.mapIso (valueFiberSymmChart x y)
  have hd : IsIso d :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (enrichedCylinderChart_geometric x y)
  have ht : IsIso t :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometric_pointedFiberToCylinder (Y x y))
  obtain ⟨h⟩ := originalEndpoint_agrees_with_model x y
  obtain ⟨he⟩ := modelEndpoint_enriched x y H₀
  have hh : c ≫ m = localize.map (originalEndpoint x y) :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans (map_homotopy h)
  have hh' : d ≫ m ≫ t = j := by
    simpa only [d, m, t, j, CategoryTheory.Functor.map_comp] using (map_homotopy he)
  exact @compareEndpointClass _ _ _ _ _ _ _ _ c d hd m t ht j v _
    (hh.trans (originalEndpointClass x y)) hh'

set_option maxHeartbeats 700000 in
/-- The literal identity comparison suffices for geometric weak equivalence
of the original chosen section map. -/
public theorem printedYonedaRightMappingToSections_geometric_of_literalIdentity [A.Quasicategory]
    (H₀ : SSet.Homotopy (printedYonedaLiteralIdentityCylinder x)
      (printedYonedaEnrichedIdentityCylinder x)) :
    simplicialGeometricWeakEquivalences (printedYonedaRightMappingToSections x y) := by
  let t : (Δ[0] : SSet.{u+1}) ⟶ _ := SSet.const (printedYonedaEvaluationVertex x)
  let _ : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let _ : ((SSet.uliftFunctor.{u+1,u}).obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let _ := kanComplex_standardPoint.{u+1}
  let _ : (pullback (printedYonedaStrictProjection y) t).KanComplex :=
    kanComplex_pullback_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)) t
  have : IsIso (localize.map (printedYonedaStrictTargetFiberComparison x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (printedYonedaStrictTargetFiberComparison_geometric x y)
  obtain ⟨c, hc⟩ := surjective_map_into_kan_of_geometric_localization localize
    (printedYonedaOriginalRightMappingValueComparison x y ≫ inv (localize.map (printedYonedaStrictTargetFiberComparison x y)))
  apply printedYonedaRightMappingToSections_geometric_of_identity_comparison x y c
  · apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    rw [hc]
    have := originalRightMappingValueComparison_isIso x y
    infer_instance
  · rw [printedYonedaRightMappingToSections_value_comparison_of_identity x y H₀, CategoryTheory.Functor.map_comp, hc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

end

end HigherToposTheory
