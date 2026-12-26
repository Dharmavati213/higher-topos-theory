module

public import HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Appendix.PresentableCombinatorialModelEquivalence
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter5.DerivedQuillenObjectUniverses
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse

/-!
# The coherent weighted-realization comparison on projective Yoneda generators

The original enriched representable isomorphisms define a cylinder in the actual derived
collage. Its endpoint diagrams use the same realization–singular presentation of the
original index.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.CombinatorialModelPresentability
open HigherToposTheory.EnrichedPresheafWeightedRealization
open HigherToposTheory.PresheafModels HigherToposTheory.SplitUniverseQuillen
open ObjectPresentation (simplifyNerveLift)
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.ProjectiveYoneda

noncomputable section

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "W" => SSet.{u + 1}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => SSet.uliftFunctor.{u + 1, u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => realizationSingularCategory.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "E" => EnrichedPresheaf SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "N" => simplicialNerveFunctor.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "nerveOf" => ObjectPresentation.nerve.{u, u + 1}

attribute [local instance] kanQuillenModelCategory

variable (K : SSet.{u}) {M : Type (u + 1)}
  [Category.{u} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  [HasColimitsOfShape (Discrete (R K)) M]
  [HasColimitsOfShape (Discrete (R K × R K)) M] [HasCoequalizers M]

local instance : ModelCategory (E (R K)) := (strictPresheafModel (R K)).model
local instance : ModelCategory (U (E (R K))) := transportModelToForgetEnrichment (E (R K))
local instance : ModelCategory (U M) := transportModelToForgetEnrichment M

variable (T : EnrichedTensors V M) (S : EnrichedCotensors V M)
  (g : EnrichedFunctor V (R K) M)

set_option hygiene false in
local notation "F" => realizationEnriched T g S

private abbrev locallyKan (K : SSet.{u}) (a b : R K) : (a ⟶[V] b).KanComplex :=
  singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj K) a b

private def originalYoneda : EnrichedFunctor V (R K) (BifibrantCategory (E (R K))) where
  obj a :=
    let p := (canonicalYoneda K).obj a
    ⟨p.obj, (isCofibrant_forgetEnrichment_iff (E (R K)) _).2 p.property.2.1,
      (isFibrant_forgetEnrichment_iff (E (R K)) _).2 p.property.2.2⟩
  map := (canonicalYoneda K).map
  map_id := (canonicalYoneda K).map_id
  map_comp := (canonicalYoneda K).map_comp

private def originalCoefficient (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    EnrichedFunctor V (R K) (BifibrantCategory M) where
  obj x := ⟨g.obj x, hBif x⟩
  map := g.map
  map_id := g.map_id
  map_comp := g.map_comp

private abbrev nativeNerveMap {B : SmallSimplicialCategory.{u}} {A : Type (u + 1)}
    [EnrichedCategory V A] (G : EnrichedFunctor V B A) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.{u}.obj B) ⟶
      ObjectPresentation.nerve.{u, u + 1} A :=
  liftedSimplicialNerveMap (D := U A) G

private abbrev indexMap (K : SSet.{u}) : L.obj K ⟶ L.obj (N.obj (R K)) :=
  L.map (coherentRealizationAdjunction.homEquiv _ _ (presentation K))

private theorem projectiveYonedaDiagram_original :
    projectiveYonedaDiagram K = indexMap K ≫ nativeNerveMap (originalYoneda K) := by
  rw [projectiveYonedaDiagram]
  apply congrArg (indexMap K ≫ ·)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ ?_
  change ((_ ≫ _) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  rfl

private abbrev sourceGenerator :=
  (originalYoneda K).comp V (ObjectPresentation.sourceInclusion F)

private abbrev targetGenerator (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :=
  (originalCoefficient K g hBif).comp V (ObjectPresentation.targetInclusion F)

private abbrev generatorIso (a : R K) :=
  realizationBifibrantYonedaIso T g (locallyKan K) a

set_option backward.isDefEq.respectTransparency false in
private def generatorComparison (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    GradedNatTrans (𝟙_ (Center V)) (sourceGenerator K T S g)
      ((show R K ⟶ R K from 𝟙 _).comp V (targetGenerator K T S g hBif)) where
  app a := eHomEquiv V (generatorIso K T g a).hom
  naturality a b := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, k⟩
    have h := realizationBifibrantYoneda_naturality T g S (locallyKan K) a b
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app h d) k
    exact he

private abbrev generatorCollage (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :=
  LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.desc (𝟙 (R K))
    (sourceGenerator K T S g) (targetGenerator K T S g hBif) (generatorComparison K T S g hBif)

private abbrev H (hM : IsSimplicialModelCategory.{u} M)
    (hg : ∀ a : R K, IsCofibrant (g.obj a)) :=
  realizationDerivedAdjunctionOnNerves K T S g hM hg

private theorem nativeNerveMap_precomp {A B : SmallSimplicialCategory.{u}}
    {C : Type (u + 1)} [EnrichedCategory V C] (f : A ⟶ B) (J : EnrichedFunctor V B C) :
    L.map (N.map f) ≫ nativeNerveMap J = nativeNerveMap (f.comp V J) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

private theorem nativeNerveMap_postcomp {B : SmallSimplicialCategory.{u}}
    {A C : Type (u + 1)} [EnrichedCategory V A] [EnrichedCategory V C]
    (J : EnrichedFunctor V B A) (G : EnrichedFunctor V A C) :
    nativeNerveMap J ≫ (simplifyNerveLift (nerveOf A)).inv ≫ ObjectPresentation.nerveMap.{u, u + 1, u + 1, u + 1} G ≫ (simplifyNerveLift (nerveOf C)).hom =
      nativeNerveMap (J.comp V G) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

private def generatorPrism (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.{u}.obj (R K)) ⊗ (Δ[1] : W) ⟶
      ObjectPresentation.nerve.{u, u + 1} (ObjectPresentation.Collage.{u, u + 1, u + 1} F) :=
  (liftCylinderIso.{u, u + 1} (N.obj (R K))).inv ≫
    L.map (coherentCollageCylinder (𝟙 (R K))) ≫ nativeNerveMap (generatorCollage K T S g hBif)
set_option backward.isDefEq.respectTransparency false in
private theorem generatorPrism_source (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    IntervalCorrespondence.intervalFace _ 0 ≫ generatorPrism K T S g hBif =
      nativeNerveMap (sourceGenerator K T S g) := by
  change SSet.ι₀ ≫ generatorPrism K T S g hBif = _
  rw [generatorPrism, ← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]
  change L.map (coherentCylinderEndpoint _ 0 ≫ coherentCollageCylinder (𝟙 (R K))) ≫ _ = _
  rw [coherentCollageCylinder_source, nativeNerveMap_precomp,
    LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.sourceInclusion_comp_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem generatorPrism_target (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    IntervalCorrespondence.intervalFace _ 1 ≫ generatorPrism K T S g hBif =
      nativeNerveMap (targetGenerator K T S g hBif) := by
  change SSet.ι₁ ≫ generatorPrism K T S g hBif = _
  rw [generatorPrism, ← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]
  change L.map (coherentCylinderEndpoint _ 1 ≫ coherentCollageCylinder (𝟙 (R K))) ≫ _ = _
  rw [coherentCollageCylinder_target, (N).map_id, Category.id_comp,
    nativeNerveMap_precomp,
    LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.targetInclusion_comp_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem originalSourceInclusion (hM : IsSimplicialModelCategory.{u} M)
    (hg : ∀ a : R K, IsCofibrant (g.obj a)) :
    (H K T S g hM hg).sourceInclusion = (simplifyNerveLift _).inv ≫ ObjectPresentation.sourceMap F := by
  change ((simplifyNerveLift _).inv ≫ (ObjectPresentation.correspondence F).source) ≫ _ = _
  rw [Category.assoc]
  change _ ≫ (ObjectPresentation.correspondence F).sourceInclusion = _
  exact congrArg (_ ≫ ·) (ObjectPresentation.correspondence_sourceInclusion F)

set_option backward.isDefEq.respectTransparency false in
private theorem originalTargetInclusion (hM : IsSimplicialModelCategory.{u} M)
    (hg : ∀ a : R K, IsCofibrant (g.obj a)) :
    (H K T S g hM hg).targetInclusion = (simplifyNerveLift _).inv ≫ ObjectPresentation.targetMap F := by
  change ((simplifyNerveLift _).inv ≫ (ObjectPresentation.correspondence F).target) ≫ _ = _
  rw [Category.assoc]
  change _ ≫ (ObjectPresentation.correspondence F).targetInclusion = _
  exact congrArg (_ ≫ ·) (ObjectPresentation.correspondence_targetInclusion F)

private theorem prism_over_of_faces {A B X : W} {C : IntervalCorrespondence A B}
    {f : X ⟶ A} {g : X ⟶ B} {P : X ⊗ (Δ[1] : W) ⟶ C.total}
    (h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ P = f ≫ C.sourceInclusion)
    (h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ P = g ≫ C.targetInclusion) :
    P ≫ C.projection = snd X Δ[1] := by
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  rintro ⟨x, i⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  have h (j : Fin 2) :
      ((IntervalCorrespondence.intervalFace X j).app (op ⦋0⦌)) x =
        (x, stdSimplex.obj₀Equiv.symm j) := by
    change (x, (Δ[1] : W).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm j)) = _
    simp [SimplexCategory.const_eq_id]
  have hproj₀ : C.sourceInclusion ≫ C.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    simp only [Category.assoc, pullback.condition, SSet.comp_const]
  have hproj₁ : C.targetInclusion ≫ C.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    simp only [Category.assoc, pullback.condition, SSet.comp_const]
  fin_cases i
  · have eq := congrArg (fun m : X ⟶ (Δ[1] : W) ↦ m.app (op ⦋0⦌) x)
      (calc
        IntervalCorrespondence.intervalFace X 0 ≫ P ≫ C.projection =
            (f ≫ C.sourceInclusion) ≫ C.projection := by rw [← Category.assoc, h₀]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          rw [Category.assoc, hproj₀, SSet.comp_const])
    change (P ≫ C.projection).app _ ((IntervalCorrespondence.intervalFace X 0).app _ x) = _ at eq
    rw [h] at eq
    exact eq.trans (by
      change (Δ[1] : W).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm (0 : Fin 2)
      simp [SimplexCategory.const_eq_id])
  · have eq := congrArg (fun m : X ⟶ (Δ[1] : W) ↦ m.app (op ⦋0⦌) x)
      (calc
        IntervalCorrespondence.intervalFace X 1 ≫ P ≫ C.projection =
            (g ≫ C.targetInclusion) ≫ C.projection := by rw [← Category.assoc, h₁]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          rw [Category.assoc, hproj₁, SSet.comp_const])
    change (P ≫ C.projection).app _ ((IntervalCorrespondence.intervalFace X 1).app _ x) = _ at eq
    rw [h] at eq
    exact eq.trans (by
      change (Δ[1] : W).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = stdSimplex.obj₀Equiv.symm (1 : Fin 2)
      simp [SimplexCategory.const_eq_id])


set_option backward.isDefEq.respectTransparency false in
/-- The weighted representable comparisons define a cylinder over the walking arrow
in the original derived collage, with the projective Yoneda and coefficient endpoints. -/
def realizationYonedaCylinder
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : R K, IsCofibrant (g.obj a))
    (hBif : letI := transportModelToForgetEnrichment M
      ∀ a : R K, Bifibrant M (g.obj a)) :
    let adj := realizationDerivedAdjunctionOnNerves K T S g hM hg
    adj.Cylinder (projectiveYonedaDiagram K ≫ adj.sourceInclusion)
      (projectiveYonedaCoefficientDiagram K g hBif ≫ adj.targetInclusion) := by
  let P := (indexMap K ▷ (Δ[1] : W)) ≫ generatorPrism K T S g hBif
  have h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ P =
      projectiveYonedaDiagram K ≫ (H K T S g hM hg).sourceInclusion := by
    dsimp only [P]
    rw [← Category.assoc, intervalFace_map, Category.assoc, generatorPrism_source,
      projectiveYonedaDiagram_original, originalSourceInclusion, Category.assoc]
    exact congrArg (indexMap K ≫ ·)
      (nativeNerveMap_postcomp (originalYoneda K) (ObjectPresentation.sourceInclusion F)).symm
  have h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ P =
      projectiveYonedaCoefficientDiagram K g hBif ≫ (H K T S g hM hg).targetInclusion := by
    dsimp only [P]
    rw [← Category.assoc, intervalFace_map, Category.assoc, generatorPrism_target,
      originalTargetInclusion]
    change _ = (indexMap K ≫ nativeNerveMap (originalCoefficient K g hBif)) ≫ _
    rw [Category.assoc]
    exact congrArg (indexMap K ≫ ·)
      (nativeNerveMap_postcomp (originalCoefficient K g hBif)
        (ObjectPresentation.targetInclusion F)).symm
  exact ⟨P, prism_over_of_faces h₀ h₁, h₀, h₁⟩

end

end HigherToposTheory.ProjectiveYoneda
