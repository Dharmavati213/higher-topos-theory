module

public import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.LocallyCartesianCriterion
public import HigherToposTheory.Chapter4.NecklaceNormalForm
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import LeanFormalizations.Quasicategories.SimplicialEnrichedCollageProduct
import HigherToposTheory.Chapter4.CoherentRealizationProducts
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter4.FatJoinGeneral
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Mapping spaces of a Cartesian edge in a correspondence

[HTT Lemma 5.2.2.10, printed p. 344](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=362).

The strict overcategory square tests the edge against vertices over the initial endpoint.
The square is automatic over the final endpoint, where the base extension fiber is empty.
Over the initial endpoint, the lower two fibers are terminal and the top map restricts a
fixed-source cone from the edge to its target.

A parameterized join probe gives a fat-cone cylinder. Its left vertex is constant and its
right vertex traces the original edge. The product comparison for coherent realization
then compares its two endpoint evaluations with composition in the geometric localization.
The Q-realization comparison carries this identity to the actual right mapping spaces.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MonoidalCategory EnrichedCategory
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (rightMappingCone rightMappingConeSource
  rightMappingConeTarget rightMappingConeDescEquiv)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap realizedHomMap_comp realizedHomMap_id vertex vertex_map homMap)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial CategoryTheory.Prod

set_option autoImplicit false

universe u

namespace HigherToposTheory

noncomputable section

/-! ### A cylinder of two mapping-space probes -/

private abbrev P : SSet.{u} := Δ[0]
private abbrev I : SSet.{u} := Δ[1]

local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

/-- Collapse the left block of the fat cone to a point. The remaining two vertices are the
source of the parameterized arrows and their common target. -/
private abbrev fatMappingCone (K : SSet.{u}) : SSet.{u} :=
  pushout (fatJoinInl K P) (toPoint K)

private abbrev fatMappingSource (K : SSet.{u}) : P ⟶ fatMappingCone K := pushout.inr _ _

private abbrev fatMappingTarget (K : SSet.{u}) : P ⟶ fatMappingCone K :=
  fatJoinInr K P ≫ pushout.inl _ _

private def fatMappingComparison (K : SSet.{u}) : fatMappingCone K ⟶ rightMappingCone K :=
  pushout.map (fatJoinInl K P) (toPoint K) (simplicialJoinInl K P) (toPoint K)
    (fatJoinComparison K P) (𝟙 P) (𝟙 K) (by simp) (by simp)

private theorem categoricalEquivalences_fatMappingComparison (K : SSet.{u}) :
    categoricalEquivalences (fatMappingComparison K) := by
  have : Mono (simplicialJoinInl K P) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  have : Mono (fatJoinInl K P) := mono_of_mono_fac (fatJoinInl_comparison K P)
  exact categoricalEquivalences_pushout_map_of_mono_left _ _ _ _ _ _ _ (by simp) (by simp)
    (categoricalEquivalences.id_mem _) (categoricalEquivalences_fatJoinComparison _ _)
    (categoricalEquivalences.id_mem _)

private theorem fatMappingSource_comparison (K : SSet.{u}) :
    fatMappingSource K ≫ fatMappingComparison K = rightMappingConeSource K := by
  change pushout.inr _ _ ≫ fatMappingComparison K =
    pushout.inr (simplicialJoinInl K P) (toPoint K)
  exact (pushout.inr_desc _ _ _).trans (Category.id_comp _)

private theorem fatMappingTarget_comparison (K : SSet.{u}) :
    fatMappingTarget K ≫ fatMappingComparison K = rightMappingConeTarget K := by
  change (fatJoinInr K P ≫ pushout.inl _ _) ≫ fatMappingComparison K =
    simplicialJoinInr K P ≫ pushout.inl (simplicialJoinInl K P) (toPoint K)
  have hc : pushout.inl _ _ ≫ fatMappingComparison K =
      fatJoinComparison K P ≫ pushout.inl (simplicialJoinInl K P) (toPoint K) :=
    pushout.inl_desc _ _ _
  exact (Category.assoc _ _ _).trans (congrArg (fatJoinInr K P ≫ ·) hc |>.trans
    (fatJoinInr_comparison_assoc _ _ _))

section FatCylinder

variable {K M : SSet.{u}}

/-- Vary the upper end of the fat cone along the given edge and hold the lower end
constantly at the source of the probes. -/
private def fatMappingCylinderCore (σ : simplicialJoin K I ⟶ M) :
    (((K ⊗ P) ⊗ I) ⊗ I) ⟶ M :=
  lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫
    fatJoinCylinderComparison K I ≫ σ

private def reorderFatCylinder (K : SSet.{u}) : (((K ⊗ P) ⊗ I) ⊗ I) ⟶ (K ⊗ I) ⊗ I :=
  lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

private theorem reorderFatCylinder_end {i : Fin 2}
    (a : K ⊗ P ⟶ (K ⊗ P) ⊗ I)
    (b : K ⊗ I ⟶ (K ⊗ I) ⊗ I)
    (ha₁ : a ≫ fst _ _ = 𝟙 _) (hb₁ : b ≫ fst _ _ = 𝟙 _)
    (ha₂ : a ≫ snd _ _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
    (hb₂ : b ≫ snd _ _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) :
    (a ▷ I) ≫ reorderFatCylinder K = lift (fst _ _ ≫ fst K P) (snd _ _) ≫ b := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [reorderFatCylinder, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, hb₁, Category.comp_id,
        reassoc_of% ha₁]
    · simp only [reorderFatCylinder, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerRight_snd,
        hb₁, Category.comp_id]
  · simp only [reorderFatCylinder, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, ha₂, hb₂, SSet.comp_const]

private theorem fatMappingCylinderCore_zero (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌)
    (hσ : simplicialJoinInl K I ≫ σ = SSet.const x) :
    ((SSet.ι₀ (X := K ⊗ P)) ▷ I) ≫ fatMappingCylinderCore σ =
      (SSet.const x : (K ⊗ P) ⊗ I ⟶ M) := by
  have h := reorderFatCylinder_end (K := K) (i := 0) SSet.ι₀ SSet.ι₀ rfl rfl rfl rfl
  change ((SSet.ι₀ (X := K ⊗ P)) ▷ I) ≫ reorderFatCylinder K ≫
    fatJoinCylinderComparison K I ≫ σ = _
  rw [← Category.assoc _ (reorderFatCylinder K), h, Category.assoc,
    ι₀_fatJoinCylinderComparison_assoc, hσ]
  simp only [SSet.comp_const]

private theorem fatMappingCylinderCore_one (σ : simplicialJoin K I ⟶ M) (f : I ⟶ M)
    (hσ : simplicialJoinInr K I ≫ σ = f) :
    ((SSet.ι₁ (X := K ⊗ P)) ▷ I) ≫ fatMappingCylinderCore σ = snd (K ⊗ P) I ≫ f := by
  have h := reorderFatCylinder_end (K := K) (i := 1) SSet.ι₁ SSet.ι₁ rfl rfl rfl rfl
  change ((SSet.ι₁ (X := K ⊗ P)) ▷ I) ≫ reorderFatCylinder K ≫
    fatJoinCylinderComparison K I ≫ σ = _
  rw [← Category.assoc _ (reorderFatCylinder K), h, Category.assoc,
    ι₁_fatJoinCylinderComparison_assoc, hσ, CartesianMonoidalCategory.lift_snd_assoc]

private abbrev whiskerRightPushout {A B C : SSet.{u}} (g : A ⟶ B) (h : A ⟶ C) :
    IsPushout (g ▷ I) (h ▷ I) (pushout.inl g h ▷ I) (pushout.inr g h ▷ I) :=
  (tensorRight I).map_isPushout (IsPushout.of_hasPushout g h)

private def fatJoinMappingCylinder (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M) (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) : fatJoin K P ⊗ I ⟶ M :=
  (whiskerRightPushout (fatJoinUpperEnd K P) (snd K P)).desc
    ((whiskerRightPushout (SSet.ι₀ (X := K ⊗ P)) (fst K P)).desc
      (fatMappingCylinderCore σ) (SSet.const x)
      (by rw [fatMappingCylinderCore_zero σ x hx, SSet.comp_const]))
    (snd P I ≫ f)
    (by rw [fatJoinUpperEnd, comp_whiskerRight, Category.assoc, IsPushout.inl_desc,
      fatMappingCylinderCore_one σ f hf, CartesianMonoidalCategory.whiskerRight_snd_assoc])

@[reassoc]
private theorem fatJoinInl_mappingCylinder (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    (fatJoinInl K P ▷ I) ≫ fatJoinMappingCylinder σ x f hx hf = SSet.const x := by
  rw [fatJoinInl, comp_whiskerRight, Category.assoc, fatJoinMappingCylinder,
    IsPushout.inl_desc, IsPushout.inr_desc]

@[reassoc]
private theorem fatJoinInr_mappingCylinder (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    (fatJoinInr K P ▷ I) ≫ fatJoinMappingCylinder σ x f hx hf = snd _ _ ≫ f :=
  IsPushout.inr_desc _ _ _ _

@[reassoc]
private theorem fatJoinCylinder_mappingCylinder (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    (fatJoinCylinder K P ▷ I) ≫ fatJoinMappingCylinder σ x f hx hf = fatMappingCylinderCore σ := by
  rw [fatJoinCylinder, comp_whiskerRight, Category.assoc, fatJoinMappingCylinder,
    IsPushout.inl_desc, IsPushout.inl_desc]

private def fatMappingCylinder (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) : fatMappingCone K ⊗ I ⟶ M :=
  (whiskerRightPushout (fatJoinInl K P) (toPoint K)).desc
    (fatJoinMappingCylinder σ x f hx hf) (SSet.const x)
    (by rw [fatJoinInl_mappingCylinder, SSet.comp_const])

private abbrev intervalVertex (i : Fin 2) : I.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def includeIntervalEnd (A : SSet.{u}) (i : Fin 2) : A ⟶ A ⊗ I :=
  lift (𝟙 A) (SSet.const (intervalVertex i))

@[reassoc]
private theorem includeIntervalEnd_whisker {A B : SSet.{u}} (g : A ⟶ B) (i : Fin 2) :
    includeIntervalEnd A i ≫ (g ▷ I) = g ≫ includeIntervalEnd B i := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [includeIntervalEnd, SSet.comp_const]

@[reassoc]
private theorem fatMappingSource_cylinder
    (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    (fatMappingSource K ▷ I) ≫ fatMappingCylinder σ x f hx hf = SSet.const x :=
  IsPushout.inr_desc _ _ _ _

@[reassoc]
private theorem fatMappingTarget_cylinder
    (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    (fatMappingTarget K ▷ I) ≫ fatMappingCylinder σ x f hx hf = snd P I ≫ f := by
  change ((fatJoinInr K P ≫ pushout.inl _ _) ▷ I) ≫ fatMappingCylinder σ x f hx hf = _
  rw [comp_whiskerRight, Category.assoc, fatMappingCylinder, IsPushout.inl_desc,
    fatJoinInr_mappingCylinder σ x f hx hf]

private theorem includeIntervalEnd_reorderFatCylinder (i : Fin 2) :
    includeIntervalEnd ((K ⊗ P) ⊗ I) i ≫ reorderFatCylinder K =
      (𝟙 K ⊗ₘ (SSet.const (X := P) (intervalVertex i))) ▷ I := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [includeIntervalEnd, reorderFatCylinder]
    · simp [includeIntervalEnd, reorderFatCylinder, SSet.comp_const]
  · simp [includeIntervalEnd, reorderFatCylinder]

set_option backward.isDefEq.respectTransparency false in
private def evaluationEnd (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (i : Fin 2)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x) : rightMappingCone K ⟶ M :=
  pushout.desc (simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.const (X := P) (intervalVertex i))) ≫ σ)
    (SSet.const x) (by
      change simplicialJoinInl K P ≫ simplicialJoinBifunctor.map
        (𝟙 K ×ₘ SSet.const (X := P) (intervalVertex i)) ≫ σ = toPoint K ≫ SSet.const x
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hx, SSet.comp_const])

set_option backward.isDefEq.respectTransparency false in
private theorem fatMappingCylinder_end
    (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M) (i : Fin 2)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    includeIntervalEnd (fatMappingCone K) i ≫ fatMappingCylinder σ x f hx hf =
      fatMappingComparison K ≫ evaluationEnd σ x i hx := by
  have hc : pushout.inl _ _ ≫ fatMappingComparison K =
      fatJoinComparison K P ≫ pushout.inl (simplicialJoinInl K P) (toPoint K) :=
    pushout.inl_desc _ _ _
  have hv : pushout.inl (simplicialJoinInl K P) (toPoint K) ≫ evaluationEnd σ x i hx =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.const (X := P) (intervalVertex i))) ≫ σ :=
    pushout.inl_desc _ _ _
  apply pushout.hom_ext
  · rw [← includeIntervalEnd_whisker_assoc, fatMappingCylinder, IsPushout.inl_desc,
      ← Category.assoc _ (fatMappingComparison K), hc, Category.assoc, hv]
    apply fatJoin.hom_ext
    · rw [← includeIntervalEnd_whisker_assoc, fatJoinInl_mappingCylinder, SSet.comp_const,
        fatJoinInl_comparison_assoc, ← Category.assoc, simplicialJoinInl_naturality,
        Category.id_comp, hx]
    · rw [← includeIntervalEnd_whisker_assoc, fatJoinCylinder_mappingCylinder,
        fatJoinCylinder_comparison_assoc, fatMappingCylinderCore]
      change includeIntervalEnd ((K ⊗ P) ⊗ I) i ≫ reorderFatCylinder K ≫
        fatJoinCylinderComparison K I ≫ σ = _
      rw [← Category.assoc _ (reorderFatCylinder K), includeIntervalEnd_reorderFatCylinder,
        ← Category.assoc, fatJoinCylinderComparison_naturality, Category.assoc]
    · rw [← includeIntervalEnd_whisker_assoc, fatJoinInr_mappingCylinder,
        fatJoinInr_comparison_assoc, reassoc_of% (simplicialJoinInr_naturality (𝟙 K)
          (SSet.const (X := P) (intervalVertex i))), hf,
        includeIntervalEnd, CartesianMonoidalCategory.lift_snd_assoc]
  · change fatMappingSource K ≫ _ = fatMappingSource K ≫ _
    rw [← includeIntervalEnd_whisker_assoc, fatMappingSource_cylinder,
      SSet.comp_const, ← Category.assoc, fatMappingSource_comparison]
    exact (pushout.inr_desc _ _ _).symm

end FatCylinder

/-! ### Naturality in the enriched homotopy category -/

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory
local notation "hC" => SimplicialMap.homotopyEnrichment
local notation "hF" => SimplicialMap.homotopyEnrichedFunctor
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

private abbrev cv (X : SSet.{u}) (a : X _⦋0⦌) : coherentRealization.obj X :=
  vertex coherentRealization coherentRealizationObjectsIso a

private theorem intervalThickeningVertex (i : Fin 2) :
    ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋1⦌).obj (cv I (intervalVertex i))).as.down = i := by
  have h := coherentRealizationObjectsIso_stdSimplex ⦋1⦌ (cv I (intervalVertex i))
  have hv : coherentRealizationObjectsIso.hom.app I (cv I (intervalVertex i)) = intervalVertex i :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app I) (intervalVertex i)
  rw [hv] at h
  exact congrArg (fun a : I _⦋0⦌ ↦ a 0) h.symm

private def isTerminal_coherentIntervalHom (i j : Fin 2) (h : i ≤ j) :
    IsTerminal (cv I.{u} (intervalVertex i) ⟶[SSet.{u}] cv I (intervalVertex j)) := by
  let a := cv I.{u} (intervalVertex i)
  let b := cv I.{u} (intervalVertex j)
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋1⦌
  letI : IsIso (e.hom.map a b) := EndpointChain.homMap_isIso e a b
  let hab : (e.hom.obj a).as ≤ (e.hom.obj b).as := by
    change (e.hom.obj a).as.down ≤ (e.hom.obj b).as.down
    change ((coherentRealizationStdSimplexIso.hom.app ⦋1⦌).obj (cv I (intervalVertex i))).as.down ≤
      ((coherentRealizationStdSimplexIso.hom.app ⦋1⦌).obj (cv I (intervalVertex j))).as.down
    rwa [intervalThickeningVertex, intervalThickeningVertex]
  let t := asIso (e.hom.map a b)
  refine IsTerminal.ofIso ?_ t.symm
  refine IsTerminal.ofUniqueHom
    (fun Y ↦ CartesianMonoidalCategory.toUnit Y ≫ SimplicialThickening.pathVertex hab)
    (fun Y f ↦ ?_)
  apply LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.interval_hom_ext

private theorem mixedProductProjection_isIso {A : SSet.{u}} (a b : A _⦋0⦌) :
    IsIso ((L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
      (fst A I) (x := (a, intervalVertex 0)) (y := (b, intervalVertex 1)) (s := a) (t := b) rfl rfl)) := by
  let G := coherentRealizationProductComparison A I
  have hG := isofibrationKernel.coherentRealizationProductComparison_isGeometricEquivalence A I
  have isoG := (SimplicialFunctor.isFullyFaithful_iff_geometric G).1 ((SimplicialFunctor.isGeometricEquivalence_iff G).1 hG).1
    (cv (A ⊗ I) (a, intervalVertex 0)) (cv (A ⊗ I) (b, intervalVertex 1))
  let D := coherentRealization.obj I
  let C := coherentRealization.obj A
  have hπ : ∀ (x y : C) (z w : D),
      z = cv I (intervalVertex 0) → w = cv I (intervalVertex 1) →
      IsIso ((SimplicialCategoryProduct.π₁ C D).map (x,z) (y,w)) := by
    intro x y z w hz hw
    subst z w
    change IsIso (fst (x ⟶[SSet.{u}] y) _)
    let t := isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide)
    have : IsIso (t.from (𝟙_ SSet.{u})) :=
      isIso_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit t _
    exact ⟨⟨lift (𝟙 _) (t.from _), by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact t.hom_ext _ _, by simp⟩⟩
  have ha := vertex_map coherentRealization coherentRealizationObjectsIso (snd A I)
    (x := (a, intervalVertex 0))
  have hb := vertex_map coherentRealization coherentRealizationObjectsIso (snd A I)
    (x := (b, intervalVertex 1))
  let z := cv (A ⊗ I) (a, intervalVertex 0)
  let w := cv (A ⊗ I) (b, intervalVertex 1)
  have instπ : IsIso ((SimplicialCategoryProduct.π₁ C D).map (G.obj z) (G.obj w)) :=
    have h (z : coherentRealization.obj (A ⊗ I)) :
        (G.obj z).2 = (coherentRealization.map (snd A I)).obj z :=
      congrArg (fun F : coherentRealization.obj (A ⊗ I) ⟶ D ↦ F.obj z)
        (coherentRealizationProductComparison_π₂ A I)
    hπ _ _ _ _ ((h z).trans ha) ((h w).trans hb)
  change IsIso ((L).map (homMap (coherentRealization.map (fst A I))
      (vertex_map coherentRealization coherentRealizationObjectsIso (fst A I) (a, intervalVertex 0))
      (vertex_map coherentRealization coherentRealizationObjectsIso (fst A I) (b, intervalVertex 1))))
  unfold homMap
  rw [Functor.map_comp]
  have isIsoC : IsIso ((L).map ((coherentRealization.map (fst A I)).map z w)) := by
    rw [← coherentRealizationProductComparison_π₁]
    change IsIso ((L).map (G.map z w ≫ (SimplicialCategoryProduct.π₁ C D).map (G.obj z) (G.obj w)))
    rw [Functor.map_comp]
    change IsIso ((L).map (G.map z w)) at isoG
    infer_instance
  infer_instance


open LeanFormalizations.Quasicategories.EnrichedEquivalence (map_precomp map_postcomp)

private abbrev hHom {X : SSet.{u}} (a b : X _⦋0⦌) : H :=
  (vtx X a ⟶[H] vtx X b)

private abbrev hMap {A B : SSet.{u}} (f : A ⟶ B) {a b : A _⦋0⦌} {x y : B _⦋0⦌}
    (hx : f.app (op ⦋0⦌) a = x) (hy : f.app (op ⦋0⦌) b = y) :
    hHom a b ⟶ hHom x y :=
  (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso f hx hy)

private def hIntervalPoint : 𝟙_ H ⟶ hHom (intervalVertex 0) (intervalVertex 1) :=
  (isTerminalLocalizedObj (L) simplicialGeometricWeakEquivalences
    (isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide))).from _

private def hEdgePoint {A : SSet.{u}} (f : I ⟶ A) {a b : A _⦋0⦌}
    (ha : f.app (op ⦋0⦌) (intervalVertex 0) = a) (hb : f.app (op ⦋0⦌) (intervalVertex 1) = b) :
    𝟙_ H ⟶ hHom a b :=
  hIntervalPoint ≫ hMap f ha hb

/-- The image of a simplicial edge as a point of the H-enriched hom from its actual
initial endpoint to its actual final endpoint. -/
def SimplicialMap.homotopyEnrichmentEdge {A : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ A) :
    𝟙_ H ⟶
      (vtx A (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ⟶[H]
        vtx A (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  hEdgePoint f rfl rfl

/-- The image of an edge is the image of the point of the forward interval hom under the
enriched hom map induced by the edge. The interval hom is terminal, so any given point
of it gives this computation. -/
theorem SimplicialMap.homotopyEnrichmentEdge_eq {A : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ A)
    (point : 𝟙_ H ⟶
      (vtx (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0) ⟶[H]
        vtx (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 1))) :
    SimplicialMap.homotopyEnrichmentEdge f =
      point ≫ (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso f
        (x := stdSimplex.obj₀Equiv.symm 0) (y := stdSimplex.obj₀Equiv.symm 1) rfl rfl) := by
  have h : hIntervalPoint = point :=
    (isTerminalLocalizedObj (L) simplicialGeometricWeakEquivalences
      (isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide))).hom_ext _ _
  unfold SimplicialMap.homotopyEnrichmentEdge hEdgePoint hMap
  rw [h]

private theorem hMap_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C)
    (he : f ≫ g = h) {a b : A _⦋0⦌} {x y : B _⦋0⦌} {s t : C _⦋0⦌}
    (hx : f.app (op ⦋0⦌) a = x) (hy : f.app (op ⦋0⦌) b = y)
    (hs : g.app (op ⦋0⦌) x = s) (ht : g.app (op ⦋0⦌) y = t)
    (hs' : h.app (op ⦋0⦌) a = s) (ht' : h.app (op ⦋0⦌) b = t) :
    hMap f hx hy ≫ hMap g hs ht = hMap h hs' ht' := by
  rw [← Functor.map_comp]
  exact congrArg (L).map (realizedHomMap_comp coherentRealization coherentRealizationObjectsIso
    he hx hy hs ht hs' ht')

private theorem hEdgePoint_comp {A B : SSet.{u}} (f : I ⟶ A) (g : A ⟶ B) (h : I ⟶ B)
    (he : f ≫ g = h) {a b : A _⦋0⦌} {x y : B _⦋0⦌}
    (ha : f.app (op ⦋0⦌) (intervalVertex 0) = a) (hb : f.app (op ⦋0⦌) (intervalVertex 1) = b)
    (hx : g.app (op ⦋0⦌) a = x) (hy : g.app (op ⦋0⦌) b = y)
    (hx' : h.app (op ⦋0⦌) (intervalVertex 0) = x) (hy' : h.app (op ⦋0⦌) (intervalVertex 1) = y) :
    hEdgePoint f ha hb ≫ hMap g hx hy = hEdgePoint h hx' hy' := by
  rw [hEdgePoint, Category.assoc, hMap_comp _ _ _ he ha hb hx hy hx' hy']
  rfl

private def preWhisker {A : SSet.{u}} {a a' b : A _⦋0⦌}
    (e : 𝟙_ H ⟶ hHom a a') : hHom a' b ⟶ hHom a b :=
  eHomWhiskerRight H (ForgetEnrichment.homOf H (C := hC A) (X := vtx A a) (Y := vtx A a') e)
    (ForgetEnrichment.of H (C := hC A) (vtx A b))

private def postWhisker {A : SSet.{u}} {a b b' : A _⦋0⦌}
    (e : 𝟙_ H ⟶ hHom b b') : hHom a b ⟶ hHom a b' :=
  eHomWhiskerLeft H (ForgetEnrichment.of H (C := hC A) (vtx A a))
    (ForgetEnrichment.homOf H (C := hC A) (X := vtx A b) (Y := vtx A b') e)

private def normalizedHMap {C D : Type u} [EnrichedCategory H C] [EnrichedCategory H D]
    (F : EnrichedFunctor H C D) {a b : C} {x y : D} (hx : F.obj a = x) (hy : F.obj b = y) :
    (a ⟶[H] b) ⟶ (x ⟶[H] y) :=
  F.map a b ≫ eqToHom (congrArg₂ (fun x y : D ↦ x ⟶[H] y) hx hy)

private theorem hMap_eq_normalized {A B : SSet.{u}} (g : A ⟶ B)
    {a b : A _⦋0⦌} {x y : B _⦋0⦌} (hx : g.app (op ⦋0⦌) a = x)
    (hy : g.app (op ⦋0⦌) b = y) :
    hMap g hx hy = normalizedHMap (hF g) (x := vtx B x) (y := vtx B y)
      ((vertex_map coherentRealization coherentRealizationObjectsIso g a).trans (congrArg (vtx B) hx))
      ((vertex_map coherentRealization coherentRealizationObjectsIso g b).trans (congrArg (vtx B) hy)) := by
  unfold hMap realizedHomMap homMap normalizedHMap
  rw [Functor.map_comp, eqToHom_map]
  rfl

private theorem normalizedHMap_post {C D : Type u} [EnrichedCategory H C] [EnrichedCategory H D]
    (F : EnrichedFunctor H C D) {a b c : C} {x y z : D}
    (hx : F.obj a = x) (hy : F.obj b = y) (hz : F.obj c = z)
    (g : 𝟙_ H ⟶ (b ⟶[H] c)) :
      eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H g) ≫
        normalizedHMap F hx hz =
      normalizedHMap F hx hy ≫ eHomWhiskerLeft H (ForgetEnrichment.of H x)
        (ForgetEnrichment.homOf H (g ≫ normalizedHMap F hy hz)) := by
  subst x y z
  simp only [normalizedHMap, eqToHom_refl, Category.comp_id]
  exact map_postcomp F (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H g)

private theorem normalizedHMap_pre {C D : Type u} [EnrichedCategory H C] [EnrichedCategory H D]
    (F : EnrichedFunctor H C D) {a b c : C} {x y z : D}
    (hx : F.obj a = x) (hy : F.obj b = y) (hz : F.obj c = z)
    (g : 𝟙_ H ⟶ (a ⟶[H] b)) :
      eHomWhiskerRight H (ForgetEnrichment.homOf H g) (ForgetEnrichment.of H c) ≫
        normalizedHMap F hx hz =
      normalizedHMap F hy hz ≫ eHomWhiskerRight H
        (ForgetEnrichment.homOf H (g ≫ normalizedHMap F hx hy)) (ForgetEnrichment.of H z) := by
  subst x y z
  simp only [normalizedHMap, eqToHom_refl, Category.comp_id]
  exact map_precomp F (ForgetEnrichment.homOf H g) (ForgetEnrichment.of H c)

private theorem hMap_post {A B : SSet.{u}} (f : A ⟶ B)
    {a b c : A _⦋0⦌} {x y z : B _⦋0⦌}
    (hx : f.app (op ⦋0⦌) a = x) (hy : f.app (op ⦋0⦌) b = y) (hz : f.app (op ⦋0⦌) c = z)
    (g : 𝟙_ H ⟶ hHom b c) :
    postWhisker (a := a) g ≫ hMap f hx hz =
      hMap f hx hy ≫ postWhisker (a := x) (g ≫ hMap f hy hz) := by
  rw [hMap_eq_normalized, hMap_eq_normalized, hMap_eq_normalized]
  exact normalizedHMap_post (hF f) (a := vtx A a) (b := vtx A b) (c := vtx A c) _ _ _ g

private theorem hMap_pre {A B : SSet.{u}} (f : A ⟶ B)
    {a b c : A _⦋0⦌} {x y z : B _⦋0⦌}
    (hx : f.app (op ⦋0⦌) a = x) (hy : f.app (op ⦋0⦌) b = y) (hz : f.app (op ⦋0⦌) c = z)
    (g : 𝟙_ H ⟶ hHom a b) :
    preWhisker (b := c) g ≫ hMap f hx hz =
      hMap f hy hz ≫ preWhisker (b := z) (g ≫ hMap f hx hy) := by
  rw [hMap_eq_normalized, hMap_eq_normalized, hMap_eq_normalized]
  exact normalizedHMap_pre (hF f) (a := vtx A a) (b := vtx A b) (c := vtx A c) _ _ _ g


private theorem normalizedHMap_id {C D : Type u} [EnrichedCategory H C] [EnrichedCategory H D]
    (F : EnrichedFunctor H C D) {a : C} {x : D} (hx : F.obj a = x) :
    eId H a ≫ normalizedHMap F hx hx = eId H x := by
  subst x
  simpa only [normalizedHMap, eqToHom_refl, Category.comp_id] using F.map_id a

private theorem hMap_eId {A B : SSet.{u}} (f : A ⟶ B) {a : A _⦋0⦌} {x : B _⦋0⦌}
    (hx : f.app (op ⦋0⦌) a = x) :
    eId H (vtx A a) ≫ hMap f hx hx = eId H (vtx B x) := by
  rw [hMap_eq_normalized]
  exact normalizedHMap_id _ _

private theorem const_vertex_app {A B : SSet.{u}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (SSet.const (X := B) a).app (op ⦋0⦌) b = a := by
  have h := SSet.yonedaEquiv_comp
    (SSet.const (X := P) b) (SSet.const (X := B) a)
  simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using h.symm

private theorem hEdgePoint_const {A : SSet.{u}} (a : A _⦋0⦌) :
    hEdgePoint (SSet.const (X := I) a) (const_vertex_app a _) (const_vertex_app a _) = eId H (vtx A a) := by
  let k : I ⟶ I := SSet.const (intervalVertex 0)
  let g : I ⟶ A := SSet.const a
  have hr : hEdgePoint k (const_vertex_app (intervalVertex 0) _) (const_vertex_app (intervalVertex 0) _) = eId H (vtx I (intervalVertex 0)) :=
    (isTerminalLocalizedObj (L) simplicialGeometricWeakEquivalences
      (isTerminal_coherentIntervalHom (0 : Fin 2) 0 le_rfl)).hom_ext _ _
  have hc := hEdgePoint_comp k g g (SSet.comp_const k a)
    (const_vertex_app (intervalVertex 0) _) (const_vertex_app (intervalVertex 0) _)
    (const_vertex_app a _) (const_vertex_app a _)
    (const_vertex_app a _) (const_vertex_app a _)
  rw [hr, hMap_eId] at hc
  exact hc.symm

private theorem hMap_id {A : SSet.{u}} (a b : A _⦋0⦌) :
    hMap (𝟙 A) (a := a) (b := b) rfl rfl = 𝟙 _ := by
  unfold hMap
  rw [realizedHomMap_id coherentRealization coherentRealizationObjectsIso rfl]
  exact CategoryTheory.Functor.map_id (L) _

private theorem preWhisker_eId {A : SSet.{u}} (a b : A _⦋0⦌) :
    preWhisker (b := b) (eId H (vtx A a)) = 𝟙 _ := by
  unfold preWhisker
  rw [ForgetEnrichment.homOf_eId]
  exact eHomWhiskerRight_id H _ _

private theorem postWhisker_eId {A : SSet.{u}} (a b : A _⦋0⦌) :
    postWhisker (a := a) (eId H (vtx A b)) = 𝟙 _ := by
  unfold postWhisker
  rw [ForgetEnrichment.homOf_eId]
  exact eHomWhiskerLeft_id H _ _

private abbrev cylinderAtVertex {A : SSet.{u}} (a : A _⦋0⦌) : I ⟶ A ⊗ I :=
  lift (SSet.const a) (𝟙 I)

private theorem cylinderAtVertex_app {A : SSet.{u}} (a : A _⦋0⦌) (i : Fin 2) :
    (cylinderAtVertex a).app (op ⦋0⦌) (intervalVertex i) =
      (a, intervalVertex i) := by
  change ((SSet.const (X := I) a).app (op ⦋0⦌) (intervalVertex i), intervalVertex i) = _
  exact Prod.ext (const_vertex_app _ _) rfl

set_option backward.isDefEq.respectTransparency false in
private theorem cylinder_hNaturality_aux {A M : SSet.{u}} (W : A ⊗ I ⟶ M) (a b : A _⦋0⦌)
    (x x' y z : M _⦋0⦌) (d e : I ⟶ M)
    (ha : cylinderAtVertex a ≫ W = d) (hb : cylinderAtVertex b ≫ W = e)
    (hx0 : W.app (op ⦋0⦌) (a, intervalVertex 0) = x)
    (hx1 : W.app (op ⦋0⦌) (a, intervalVertex 1) = x')
    (hy0 : W.app (op ⦋0⦌) (b, intervalVertex 0) = y)
    (hz1 : W.app (op ⦋0⦌) (b, intervalVertex 1) = z)
    (hx : d.app (op ⦋0⦌) (intervalVertex 0) = x)
    (hx' : d.app (op ⦋0⦌) (intervalVertex 1) = x')
    (hy : e.app (op ⦋0⦌) (intervalVertex 0) = y)
    (hz : e.app (op ⦋0⦌) (intervalVertex 1) = z) :
    hMap (includeIntervalEnd A 0 ≫ W) hx0 hy0 ≫ postWhisker (a := x) (hEdgePoint e hy hz) =
      hMap (includeIntervalEnd A 1 ≫ W) hx1 hz1 ≫ preWhisker (b := z) (hEdgePoint d hx hx') := by
  let u := hEdgePoint (cylinderAtVertex a) (cylinderAtVertex_app a 0) (cylinderAtVertex_app a 1)
  let v := hEdgePoint (cylinderAtVertex b) (cylinderAtVertex_app b 0) (cylinderAtVertex_app b 1)
  let s₀ := hMap (includeIntervalEnd A 0) (a := a) (b := b) (x := (a, intervalVertex 0))
    (y := (b, intervalVertex 0)) (by rfl) (by rfl)
  let s₁ := hMap (includeIntervalEnd A 1) (a := a) (b := b) (x := (a, intervalVertex 1))
    (y := (b, intervalVertex 1)) (by rfl) (by rfl)
  let pr := fst A I
  have pointPr (d : A _⦋0⦌) :
      hEdgePoint (cylinderAtVertex d) (cylinderAtVertex_app d 0) (cylinderAtVertex_app d 1) ≫
        hMap pr (x := d) (y := d) rfl rfl = eId H (vtx A d) := by
    rw [hEdgePoint_comp (cylinderAtVertex d) pr (SSet.const d)
      (CartesianMonoidalCategory.lift_fst _ _)
      (cylinderAtVertex_app d 0) (cylinderAtVertex_app d 1) rfl rfl
      (const_vertex_app d _) (const_vertex_app d _), hEdgePoint_const]
  have sectionPr (i : Fin 2) :
      hMap (includeIntervalEnd A i) (a := a) (b := b) (x := (a, intervalVertex i)) (y := (b, intervalVertex i)) (by rfl) (by rfl) ≫
        hMap pr (x := a) (y := b) rfl rfl = 𝟙 _ := by
    exact (hMap_comp (includeIntervalEnd A i) pr (𝟙 A)
      (CartesianMonoidalCategory.lift_fst _ _) rfl rfl rfl rfl rfl rfl).trans (hMap_id a b)
  have : IsIso (hMap pr (a := (a, intervalVertex 0)) (b := (b, intervalVertex 1)) rfl rfl) :=
    mixedProductProjection_isIso a b
  have hn : s₀ ≫ postWhisker (a := (a, intervalVertex 0)) v =
      s₁ ≫ preWhisker (b := (b, intervalVertex 1)) u := by
    apply (cancel_mono (hMap pr (a := (a, intervalVertex 0)) (b := (b, intervalVertex 1)) rfl rfl)).1
    rw [Category.assoc, hMap_post pr rfl rfl rfl v, Category.assoc,
      hMap_pre pr rfl rfl rfl u]
    dsimp only [u, v, s₀, s₁]
    rw [pointPr, pointPr, postWhisker_eId a b, preWhisker_eId a b]
    exact ((congrArg (hMap (includeIntervalEnd A 0) _ _ ≫ ·)
      (Category.comp_id _)).trans (sectionPr 0)).trans
      (((congrArg (hMap (includeIntervalEnd A 1) _ _ ≫ ·)
        (Category.comp_id _)).trans (sectionPr 1)).symm)
  have h := congrArg (· ≫ hMap W hx0 hz1) hn
  rw [Category.assoc, hMap_post W hx0 hy0 hz1, Category.assoc, hMap_pre W hx0 hx1 hz1] at h
  dsimp only [u, v, s₀, s₁] at h
  rw [hEdgePoint_comp _ _ _ ha (cylinderAtVertex_app a 0) (cylinderAtVertex_app a 1)
      hx0 hx1 hx hx',
    hEdgePoint_comp _ _ _ hb (cylinderAtVertex_app b 0) (cylinderAtVertex_app b 1) hy0 hz1 hy hz,
    ← Category.assoc, hMap_comp _ _ _ rfl rfl rfl hx0 hy0 hx0 hy0, ← Category.assoc,
    hMap_comp _ _ _ rfl rfl rfl hx1 hz1 hx1 hz1] at h
  exact h

private theorem cylinder_hNaturality {A M : SSet.{u}} (W : A ⊗ I ⟶ M) (a b : A _⦋0⦌)
    (x y z : M _⦋0⦌) (e : I ⟶ M)
    (ha : cylinderAtVertex a ≫ W = SSet.const x) (hb : cylinderAtVertex b ≫ W = e)
    (hx0 : W.app (op ⦋0⦌) (a, intervalVertex 0) = x)
    (hx1 : W.app (op ⦋0⦌) (a, intervalVertex 1) = x)
    (hy0 : W.app (op ⦋0⦌) (b, intervalVertex 0) = y)
    (hz1 : W.app (op ⦋0⦌) (b, intervalVertex 1) = z)
    (hy : e.app (op ⦋0⦌) (intervalVertex 0) = y)
    (hz : e.app (op ⦋0⦌) (intervalVertex 1) = z) :
    hMap (includeIntervalEnd A 0 ≫ W) hx0 hy0 ≫ postWhisker (a := x) (hEdgePoint e hy hz) =
      hMap (includeIntervalEnd A 1 ≫ W) hx1 hz1 := by
  have h := cylinder_hNaturality_aux W a b x x y z (SSet.const x) e ha hb hx0 hx1 hy0 hz1
    (const_vertex_app x _) (const_vertex_app x _) hy hz
  simpa only [hEdgePoint_const, preWhisker_eId, Category.comp_id] using h

/-! ### Comparison of a parameterized join probe with H-composition -/

section ProbeComposition

variable {K M : SSet.{u}}

private abbrev coneA (K : SSet.{u}) : (rightMappingCone K) _⦋0⦌ :=
  SSet.yonedaEquiv (rightMappingConeSource K)

private abbrev coneB (K : SSet.{u}) : (rightMappingCone K) _⦋0⦌ :=
  SSet.yonedaEquiv (rightMappingConeTarget K)

private abbrev fatA (K : SSet.{u}) : (fatMappingCone K) _⦋0⦌ :=
  SSet.yonedaEquiv (fatMappingSource K)

private abbrev fatB (K : SSet.{u}) : (fatMappingCone K) _⦋0⦌ :=
  SSet.yonedaEquiv (fatMappingTarget K)

private theorem fatCompareA (K : SSet.{u}) :
    (fatMappingComparison K).app (op ⦋0⦌) (fatA K) = coneA K := by
  rw [← SSet.yonedaEquiv_comp, fatMappingSource_comparison]

private theorem fatCompareB (K : SSet.{u}) :
    (fatMappingComparison K).app (op ⦋0⦌) (fatB K) = coneB K := by
  rw [← SSet.yonedaEquiv_comp, fatMappingTarget_comparison]

private theorem evalA (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (i : Fin 2)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x) :
    (evaluationEnd σ x i hx).app (op ⦋0⦌) (coneA K) = x := by
  rw [← SSet.yonedaEquiv_comp]
  exact (congrArg SSet.yonedaEquiv (pushout.inr_desc _ _ _)).trans (SSet.yonedaEquiv_const x)

set_option backward.isDefEq.respectTransparency false in
private theorem evalB (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M) (i : Fin 2)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    (evaluationEnd σ x i hx).app (op ⦋0⦌) (coneB K) = f.app (op ⦋0⦌) (intervalVertex i) := by
  rw [← SSet.yonedaEquiv_comp]
  calc
    _ = SSet.yonedaEquiv (SSet.const (X := P) (intervalVertex i) ≫ f) := by
      apply congrArg SSet.yonedaEquiv
      change (simplicialJoinInr K P ≫ pushout.inl (simplicialJoinInl K P) (toPoint K)) ≫
        evaluationEnd σ x i hx =
        SSet.const (intervalVertex i) ≫ f
      have h : pushout.inl (simplicialJoinInl K P) (toPoint K) ≫ evaluationEnd σ x i hx =
          simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.const (X := P) (intervalVertex i)) ≫ σ :=
        pushout.inl_desc _ _ _
      rw [Category.assoc, h, reassoc_of% (simplicialJoinInr_naturality (𝟙 K)
        (SSet.const (X := P) (intervalVertex i))), hf]
    _ = _ := by rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem cylinderAtVertex_factor {A : SSet.{u}} (v : P ⟶ A) :
    cylinderAtVertex (SSet.yonedaEquiv v) = lift (toPoint I) (𝟙 I) ≫ (v ▷ I) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
    have h : v = SSet.const (SSet.yonedaEquiv v) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [congrArg (toPoint I ≫ ·) h, SSet.comp_const]
  · simp [cylinderAtVertex]

private theorem evaluationEnd_naturality
    (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    hMap (evaluationEnd σ x 0 hx) (evalA σ x 0 hx) (evalB σ x f 0 hx hf) ≫
        postWhisker (a := x) (hEdgePoint f rfl rfl) =
      hMap (evaluationEnd σ x 1 hx) (evalA σ x 1 hx) (evalB σ x f 1 hx hf) := by
  let W := fatMappingCylinder σ x f hx hf
  let A := fatMappingCone K
  let a := fatA K
  let b := fatB K
  let j := fatMappingComparison K
  have ha : cylinderAtVertex a ≫ W = SSet.const x := by
    rw [cylinderAtVertex_factor, Category.assoc, fatMappingSource_cylinder, SSet.comp_const]
  have hb : cylinderAtVertex b ≫ W = f := by
    rw [cylinderAtVertex_factor, Category.assoc, fatMappingTarget_cylinder,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  have hx' (i : Fin 2) : W.app (op ⦋0⦌) (a, intervalVertex i) = x := by
    have h := congrArg (fun k : I ⟶ M ↦ k.app (op ⦋0⦌) (intervalVertex i)) ha
    change W.app (op ⦋0⦌) ((cylinderAtVertex a).app (op ⦋0⦌) (intervalVertex i)) =
      (SSet.const (X := I) x).app (op ⦋0⦌) (intervalVertex i) at h
    rw [cylinderAtVertex_app, const_vertex_app] at h
    exact h
  have hy' (i : Fin 2) : W.app (op ⦋0⦌) (b, intervalVertex i) =
      f.app (op ⦋0⦌) (intervalVertex i) := by
    have h := congrArg (fun k : I ⟶ M ↦ k.app (op ⦋0⦌) (intervalVertex i)) hb
    change W.app (op ⦋0⦌) ((cylinderAtVertex b).app (op ⦋0⦌) (intervalVertex i)) =
      f.app (op ⦋0⦌) (intervalVertex i) at h
    rwa [cylinderAtVertex_app] at h
  have h := cylinder_hNaturality W a b x _ _ f ha hb (hx' 0) (hx' 1) (hy' 0) (hy' 1) rfl rfl
  have factor (i : Fin 2) :
      hMap (includeIntervalEnd A i ≫ W) (hx' i) (hy' i) =
        hMap j (fatCompareA K) (fatCompareB K) ≫
          hMap (evaluationEnd σ x i hx) (evalA σ x i hx) (evalB σ x f i hx hf) := by
    exact (hMap_comp _ _ _ (fatMappingCylinder_end σ x f i hx hf).symm
      (fatCompareA K) (fatCompareB K) (evalA σ x i hx) (evalB σ x f i hx hf) (hx' i) (hy' i)).symm
  have isIsoJ : IsIso (hMap j (fatCompareA K) (fatCompareB K)) := by
    have hj := (SimplicialMap.isGeometricEquivalence_iff j).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_fatMappingComparison K))
    have hi := (SimplicialMap.isFullyFaithful_iff (L) j).1 hj.1 a b
    unfold hMap realizedHomMap homMap at hi ⊢
    rw [Functor.map_comp, isIso_comp_right_iff] at hi ⊢
    exact hi
  rw [factor 0, factor 1, Category.assoc] at h
  exact (cancel_epi (hMap j (fatCompareA K) (fatCompareB K))).1 h

private theorem const_yonedaVertex {A : SSet.{u}} (a : P ⟶ A) :
    SSet.const (X := P) (SSet.yonedaEquiv a) = a := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private def rightConeUniversalProbe (K : SSet.{u}) : K ⟶ rightMappingSpace (coneA K) (coneB K) :=
  (rightMappingSpaceHomEquiv K (coneA K) (coneB K)).symm
    ((rightMappingConeDescEquiv K (coneA K) (coneB K)).symm
      ⟨𝟙 _, by rw [Category.comp_id]; exact (const_yonedaVertex _).symm,
        by rw [Category.comp_id]; exact (const_yonedaVertex _).symm⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeUniversalProbe_val (K : SSet.{u}) :
    (rightMappingSpaceHomEquiv K (coneA K) (coneB K) (rightConeUniversalProbe K)).val =
      pushout.inl (simplicialJoinInl K P) (toPoint K) := by
  rw [rightConeUniversalProbe, Equiv.apply_symm_apply]
  exact Category.comp_id _

private def evaluationProbe (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (i : Fin 2) (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    K ⟶ rightMappingSpace x (f.app (op ⦋0⦌) (intervalVertex i)) :=
  (rightMappingSpaceHomEquiv K _ _).symm
    ⟨simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.const (X := P) (intervalVertex i))) ≫ σ,
      by rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hx],
      by rw [reassoc_of% (simplicialJoinInr_naturality (𝟙 K)
        (SSet.const (X := P) (intervalVertex i))), hf, SSet.const_comp]⟩

private theorem rightConeProbe_naturality (g : rightMappingCone K ⟶ M) (x y : M _⦋0⦌)
    (hx : g.app (op ⦋0⦌) (coneA K) = x) (hy : g.app (op ⦋0⦌) (coneB K) = y)
    (a : K ⟶ rightMappingSpace x y)
    (ha : (rightMappingSpaceHomEquiv K x y a).val =
      pushout.inl (simplicialJoinInl K P) (toPoint K) ≫ g) :
    (L).map (rightMappingRealization.map a ≫ rightMappingComparison x y) =
      (L).map (rightMappingRealization.map (rightConeUniversalProbe K) ≫
        rightMappingComparison (coneA K) (coneB K)) ≫ hMap g hx hy := by
  subst x y
  have eq : rightConeUniversalProbe K ≫ rightMappingSpaceMap g (coneA K) (coneB K) = a := by
    apply (rightMappingSpaceHomEquiv K _ _).injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv, rightConeUniversalProbe_val, ha]
    rfl
  rw [← eq, Functor.map_comp_assoc, rightMappingComparison_naturality,
    ← Category.assoc, Functor.map_comp]

private theorem evaluationProbe_naturality
    (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (i : Fin 2) (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    (L).map (rightMappingRealization.map (evaluationProbe σ x f i hx hf) ≫
      rightMappingComparison x (f.app (op ⦋0⦌) (intervalVertex i))) =
    (L).map (rightMappingRealization.map (rightConeUniversalProbe K) ≫
      rightMappingComparison (coneA K) (coneB K)) ≫
      hMap (evaluationEnd σ x i hx) (evalA σ x i hx) (evalB σ x f i hx hf) := by
  apply rightConeProbe_naturality
  rw [evaluationProbe, Equiv.apply_symm_apply]
  exact (pushout.inl_desc _ _ _).symm

private theorem evaluationProbe_composition
    (σ : simplicialJoin K I ⟶ M) (x : M _⦋0⦌) (f : I ⟶ M)
    (hx : simplicialJoinInl K I ≫ σ = SSet.const x)
    (hf : simplicialJoinInr K I ≫ σ = f) :
    (L).map (rightMappingRealization.map (evaluationProbe σ x f 0 hx hf) ≫
      rightMappingComparison x (f.app (op ⦋0⦌) (intervalVertex 0))) ≫
      postWhisker (a := x) (hEdgePoint f rfl rfl) =
    (L).map (rightMappingRealization.map (evaluationProbe σ x f 1 hx hf) ≫
      rightMappingComparison x (f.app (op ⦋0⦌) (intervalVertex 1))) := by
  rw [evaluationProbe_naturality σ x f 0 hx hf, evaluationProbe_naturality σ x f 1 hx hf,
    Category.assoc, evaluationEnd_naturality σ x f hx hf]

end ProbeComposition

variable {M : SSet.{u}} (p : M ⟶ Δ[1]) (f : (Δ[1] : SSet.{u}) ⟶ M)

/-- The initial vertex of the standard interval. -/
private abbrev intervalZero : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private theorem isIso_of_empty_vertices {X Y : SSet.{u}} (g : X ⟶ Y)
    (hy : IsEmpty (Y _⦋0⦌)) : IsIso g := by
  have emptyInDegree (n : SimplexCategoryᵒᵖ) : IsEmpty (Y.obj n) :=
    ⟨fun y ↦ hy.false (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y)⟩
  let (n : SimplexCategoryᵒᵖ) : IsIso (g.app n) := by
    let := emptyInDegree n
    exact (isIso_iff_bijective _).2
      ⟨fun x _ _ ↦ isEmptyElim (g.app n x), fun y ↦ isEmptyElim y⟩
  exact NatIso.isIso_of_isIso_app g

/-- Over the initial vertex, the bottom of the actual Cartesian-edge test square is an
isomorphism. Thus its top map gives the same test as the strict gap map. -/
private theorem hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_iff
    (x : (Δ[0] : SSet.{u}) ⟶ M) [IsIso (cartesianEdgeFiberSquareBottom p f x)] :
    HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop f x) ↔
      HasSimplicialHomotopyInverse (cartesianEdgeFiberComparison p f x) := by
  have : IsIso (pullback.fst (cartesianEdgeFiberSquareRight p f x)
      (cartesianEdgeFiberSquareBottom p f x)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  have := isIso_cartesianEdgeFiberPullbackComparison p f x
  have e : cartesianEdgeFiberSquareTop f x = cartesianEdgeFiberComparison p f x ≫
      (cartesianEdgeFiberPullbackComparison p f x ≫ pullback.fst _ _) := by
    rw [cartesianEdgeFiberComparison_comp_pullbackComparison_assoc,
      pullback.lift_fst]
  rw [e]
  let : IsIso (cartesianEdgeFiberPullbackComparison p f x ≫
    pullback.fst (cartesianEdgeFiberSquareRight p f x) (cartesianEdgeFiberSquareBottom p f x)) :=
    inferInstance
  exact (hasSimplicialHomotopyInverse_comp_isIso_iff (cartesianEdgeFiberComparison p f x)
    (cartesianEdgeFiberPullbackComparison p f x ≫
      pullback.fst (cartesianEdgeFiberSquareRight p f x) (cartesianEdgeFiberSquareBottom p f x)))

/-- The interval Cartesian criterion can test the actual fixed-source edge
restriction at the vertices over zero. -/
theorem isPCartesianEdge_iff_intervalTop [InnerFibration p]
    (hf : f ≫ p = 𝟙 Δ[1]) :
    IsPCartesianEdge p f ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ M, x ≫ p = stdSimplex.δ (1 : Fin 2) →
        HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop f x) := by
  rw [isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison]
  have isIsoBottom (x : (Δ[0] : SSet.{u}) ⟶ M) (hx : x ≫ p = intervalZero) :
      IsIso (cartesianEdgeFiberSquareBottom p f x) := by
    let t := isTerminalSimplicialOvercategoryFiberStdSimplex (f ≫ p) (x ≫ p)
      (by rw [hf, hx]; decide)
    let t' := isTerminalSimplicialOvercategoryFiberStdSimplex
      (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) (x ≫ p)
      (by rw [hf, hx]; decide)
    exact isIso_of_isTerminal t t' _
  constructor
  · intro h x hx
    have := isIsoBottom x hx
    exact (hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_iff p f x).2 (h x)
  · intro h x
    by_cases hx : x ≫ p = intervalZero
    · have := isIsoBottom x hx
      exact (hasSimplicialHomotopyInverse_cartesianEdgeFiberSquareTop_iff p f x).1 (h x hx)
    · have hx' : SSet.yonedaEquiv (x ≫ p) 0 = 1 := by
        have hne : SSet.yonedaEquiv (x ≫ p) 0 ≠ 0 := by
          intro he
          apply hx
          apply SSet.yonedaEquiv.injective
          ext i
          fin_cases i
          exact congrArg Fin.val he
        generalize SSet.yonedaEquiv (x ≫ p) 0 = i at hne ⊢
        fin_cases i
        · exact (hne rfl).elim
        · rfl
      have hE : IsEmpty ((simplicialOvercategoryFiber (f ≫ p) (x ≫ p)) _⦋0⦌) :=
        isEmpty_simplicialOvercategoryFiber_stdSimplex _ _ (by rw [hf, hx']; decide)
      have hT : IsEmpty
          ((relativeSimplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2)) f p x) _⦋0⦌) :=
        ⟨fun a ↦ hE.false
          ((cartesianEdgeFiberPullbackComparison p f x ≫ pullback.snd _ _).app _ a)⟩
      have := isIso_of_empty_vertices (cartesianEdgeFiberComparison p f x) hT
      exact hasSimplicialHomotopyInverse_of_isIso _


/-- The strict fiber of a correspondence at the initial endpoint. -/
abbrev correspondenceSourceFiber (p : M ⟶ Δ[1]) : SSet.{u} :=
  pullback p (stdSimplex.δ (1 : Fin 2))

/-- Inclusion of the strict initial fiber in the total simplicial set. -/
abbrev correspondenceSourceInclusion (p : M ⟶ Δ[1]) :
    correspondenceSourceFiber p ⟶ M :=
  pullback.fst _ _

private theorem correspondenceSourceInclusion_vertex (u : (correspondenceSourceFiber p) _⦋0⦌) :
    (SSet.const (X := P) ((correspondenceSourceInclusion p).app (op ⦋0⦌) u)) ≫ p =
      intervalZero := by
  rw [← SSet.const_comp, Category.assoc, pullback.condition, ← Category.assoc]
  rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const u ≫ pullback.snd p intervalZero) (𝟙 P),
    Category.id_comp]

/-- Inclusion of the literal initial fiber induces an isomorphism of the
actual right mapping simplicial sets. -/
theorem isIso_rightMappingSpaceMap_correspondenceSourceInclusion
    (u v : (correspondenceSourceFiber p) _⦋0⦌) :
    IsIso (rightMappingSpaceMap (correspondenceSourceInclusion p) u v) := by
  let j := correspondenceSourceInclusion p
  let x : P ⟶ M := SSet.const (j.app (op ⦋0⦌) u)
  let y : P ⟶ M := SSet.const (j.app (op ⦋0⦌) v)
  have hx : x ≫ p = intervalZero := correspondenceSourceInclusion_vertex p u
  have hy : y ≫ p = intervalZero := correspondenceSourceInclusion_vertex p v
  let t : P ⟶ simplicialOvercategoryFiber intervalZero (x ≫ p) :=
    (simplicialOvercategoryFiberHomEquiv intervalZero (x ≫ p) P).symm
      ⟨toPoint _ ≫ intervalZero, by
        constructor
        · rw [← Category.assoc, hx, stdSimplex.isTerminalObj₀.hom_ext
            (simplicialJoinInl _ _ ≫ toPoint _) (toPoint _)]
        · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            (simplicialJoinInr _ _ ≫ toPoint _) (𝟙 P), Category.id_comp]⟩
  have ht : IsIso t := by
    apply isIso_of_isTerminal stdSimplex.isTerminalObj₀
    exact isTerminalSimplicialOvercategoryFiberStdSimplex intervalZero (x ≫ p) (by rw [hx])
  have eq : 𝟙 P ≫ y ≫ p = intervalZero := by simpa only [Category.id_comp] using hy
  have pb := isPullback_rightMappingSpaceMap_strictFiber p (isPullback_strictFiber p intervalZero)
    eq t (by simp only [t, Equiv.apply_symm_apply]) u v
    (show SSet.const (j.app (op ⦋0⦌) u) = x from rfl)
    (show SSet.const (j.app (op ⦋0⦌) v) = y from rfl)
  have := pb.isIso_fst_of_isIso
  exact IsIso.of_isIso_comp_right _ (simplicialOvercategoryFiberCongr rfl rfl).hom


private abbrev mainH : SSet.{u} ⥤ SimplicialGeometricHomotopyCategory.{u} :=
  toSimplicialGeometricHomotopyCategory

private theorem isIso_mainH_map_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (g : X ⟶ Y) :
    IsIso (mainH.map g) ↔ HasSimplicialHomotopyInverse g := by
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan]
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  let F := (Localization.uniq mainH K simplicialGeometricWeakEquivalences).functor
  let e := Localization.compUniqFunctor mainH K simplicialGeometricWeakEquivalences
  rw [← NatIso.isIso_map_iff e g]
  change IsIso (mainH.map g) ↔ IsIso (F.map (mainH.map g))
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_reflects_iso _ F⟩

private theorem isIso_sourceRestriction [M.Quasicategory] (x : P ⟶ M) :
    IsIso (mainH.map (simplicialOvercategoryFiberRestrict
      (stdSimplex.δ (1 : Fin 2)) rfl x :
      simplicialOvercategoryFiber f x ⟶
        simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f) x)) := by
  have := kanComplex_simplicialOvercategoryFiber f x
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ f) x
  apply (isIso_mainH_map_iff _).2
  have h := trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
    (stdSimplex.δ (1 : Fin 2)) LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint
    f x
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h

/-- The initial endpoint of the given edge as a vertex of the strict initial fiber. -/
def correspondenceSourceVertex (hf : f ≫ p = 𝟙 Δ[1]) :
    (correspondenceSourceFiber p) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ f) (𝟙 P)
    (by rw [Category.assoc, hf, Category.comp_id, Category.id_comp]))

private theorem correspondenceSourceVertex_inclusion_const (hf : f ≫ p = 𝟙 Δ[1]) :
    SSet.const (X := P) ((correspondenceSourceInclusion p).app
      (op ⦋0⦌) (correspondenceSourceVertex p f hf)) = stdSimplex.δ (1 : Fin 2) ≫ f := by
  apply yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, correspondenceSourceVertex, ← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)

/-- The source in the strict initial fiber maps to the source of the actual edge. -/
theorem correspondenceSourceVertex_inclusion (hf : f ≫ p = 𝟙 Δ[1]) :
    (correspondenceSourceInclusion p).app (op ⦋0⦌) (correspondenceSourceVertex p f hf) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  have h := correspondenceSourceVertex_inclusion_const p f hf
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

/-- The strict fiber of a correspondence at the final endpoint. -/
abbrev correspondenceTargetFiber (p : M ⟶ Δ[1]) : SSet.{u} :=
  pullback p (stdSimplex.δ (0 : Fin 2))

/-- The terminal endpoint of the given edge as a vertex of the strict final fiber. -/
def correspondenceTargetVertex (hf : f ≫ p = 𝟙 Δ[1]) : (correspondenceTargetFiber p) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ f) (𝟙 Δ[0])
    (by rw [Category.assoc, hf, Category.comp_id, Category.id_comp]))

/-- The target in the strict final fiber maps to the target of the actual edge. -/
theorem correspondenceTargetVertex_inclusion (hf : f ≫ p = 𝟙 Δ[1]) :
    (pullback.fst p (stdSimplex.δ (0 : Fin 2))).app (op ⦋0⦌)
      (correspondenceTargetVertex p f hf) =
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  unfold correspondenceTargetVertex
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, stdSimplex.δ_zero_eq_const,
    SSet.const_comp, SSet.yonedaEquiv_const]

private theorem exists_correspondenceSourceVertexLift (x : P ⟶ M) (hx : x ≫ p = intervalZero) :
    ∃ u : (correspondenceSourceFiber p) _⦋0⦌,
      SSet.const (X := P) ((correspondenceSourceInclusion p).app (op ⦋0⦌) u) = x := by
  let z := pullback.lift x (𝟙 P) (hx.trans (Category.id_comp _).symm)
  refine ⟨yonedaEquiv z, yonedaEquiv.injective ?_⟩
  rw [yonedaEquiv_const, ← yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)

private abbrev correspondenceTestSource (u : (correspondenceSourceFiber p) _⦋0⦌) : P ⟶ M :=
  SSet.const ((correspondenceSourceInclusion p).app (op ⦋0⦌) u)

private abbrev fixedSourceEdgeCone (x : M _⦋0⦌) : SSet.{u} :=
  simplicialOvercategoryFiber f (SSet.const x : P ⟶ M)

private def edgeEndpointRestriction (x : M _⦋0⦌) (i : Fin 2) :
    fixedSourceEdgeCone f x ⟶ rightMappingSpace x (f.app (op ⦋0⦌) (intervalVertex i)) :=
  simplicialOvercategoryFiberRestrict (SSet.const (X := P) (intervalVertex i))
    (SSet.const_comp _ _) (SSet.const x)

private theorem edgeEndpointRestriction_eq (x : M _⦋0⦌) (i : Fin 2)
    (k : P ⟶ I) (hk : k = SSet.const (X := P) (intervalVertex i)) :
    edgeEndpointRestriction f x i =
      simplicialOvercategoryFiberRestrict k rfl (SSet.const x) ≫
        (simplicialOvercategoryFiberCongr (hk ▸ SSet.const_comp (intervalVertex i) f) rfl).hom := by
  subst k
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightMappingSpaceHomEquiv_val, rightMappingSpaceHomEquiv_val,
    simplicialOvercategoryFiberHomEquiv_congr_hom, edgeEndpointRestriction,
    simplicialOvercategoryFiberHomEquiv_restrict_self,
    simplicialOvercategoryFiberHomEquiv_restrict_self]

private theorem isIso_hLocalized_rightMappingRealization_iff {A B : SSet.{u}} (g : A ⟶ B) :
    IsIso (mainH.map (rightMappingRealization.map g)) ↔ IsIso (mainH.map g) := by
  have hw (X : SSet.{u}) : IsIso (mainH.map (coherentRightMappingProjection.app X)) :=
    Localization.inverts mainH simplicialGeometricWeakEquivalences _
      (coherentRightMappingProjection_geometricWeakEquivalence X)
  rw [← isIso_comp_right_iff _ (mainH.map (coherentRightMappingProjection.app B)),
    ← Functor.map_comp, coherentRightMappingProjection.naturality, Functor.map_comp,
    isIso_comp_left_iff]
  rfl

private theorem isIso_hRightMappingComparison [M.Quasicategory] (x y : M _⦋0⦌) :
    IsIso (mainH.map (rightMappingComparison x y)) :=
  Localization.inverts mainH simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_rightMappingComparison x y)

private theorem edgeEndpointRestriction_composition (x : M _⦋0⦌) :
    (L).map (rightMappingRealization.map (edgeEndpointRestriction f x 0) ≫
      rightMappingComparison x (f.app (op ⦋0⦌) (intervalVertex 0))) ≫
      postWhisker (a := x) (hEdgePoint f rfl rfl) =
    (L).map (rightMappingRealization.map (edgeEndpointRestriction f x 1) ≫
      rightMappingComparison x (f.app (op ⦋0⦌) (intervalVertex 1))) := by
  let E := fixedSourceEdgeCone f x
  let w := simplicialOvercategoryFiberHomEquiv f (SSet.const x) E (𝟙 E)
  have hx : simplicialJoinInl E I ≫ w.val = SSet.const x :=
    w.property.1.trans (SSet.comp_const _ _)
  have hEq (i : Fin 2) :
      edgeEndpointRestriction f x i = evaluationProbe w.val x f i hx w.property.2 := by
    apply (rightMappingSpaceHomEquiv E _ _).injective
    apply Subtype.ext
    rw [evaluationProbe, Equiv.apply_symm_apply, rightMappingSpaceHomEquiv_val,
      edgeEndpointRestriction, simplicialOvercategoryFiberHomEquiv_restrict_self]
  rw [hEq 0, hEq 1, evaluationProbe_composition]

open LeanFormalizations.Quasicategories (toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan
  rightMappingSpaceOverEdgeToSource
  rightMappingSpaceOverEdgeToTarget rightMappingSpaceOverEdgeSection
  rightMappingSpaceOverEdgeSection_comp rightMappingSpacePostcompose coneFiberRestrictTo
  coneFiberRestrictTo_fst coneFiberRestrictTo_snd leftJoinExtensionsRestrictTo)

private theorem overcategoryFiberRestrict_comp_isoShared {K X : SSet.{u}}
    {r : K ⟶ X} {s : P ⟶ X} (k : P ⟶ K) (hk : k ≫ r = s) (x : X _⦋0⦌) :
    simplicialOvercategoryFiberRestrict k hk (SSet.const x) ≫
        (simplicialOvercategoryPullbackIsoShared s (SSet.const x)).hom =
      (simplicialOvercategoryPullbackIsoShared r (SSet.const x)).hom ≫
        coneFiberRestrictTo k hk x := by
  subst s
  apply pullback.hom_ext
  · simp only [Category.assoc, simplicialOvercategoryPullbackIsoShared_hom_fst,
      simplicialOvercategoryFiberRestrict_fst_assoc, coneFiberRestrictTo_fst]
    rw [← Category.assoc _ _ (leftJoinExtensionsRestrictTo k rfl),
      simplicialOvercategoryPullbackIsoShared_hom_fst,
      Category.assoc, simplicialOvercategoryRestrict_isoShared]
    simp only [leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
  · simp only [Category.assoc, simplicialOvercategoryPullbackIsoShared_hom_snd,
      simplicialOvercategoryFiberRestrict_snd, coneFiberRestrictTo_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingSpaceIso_eq_fiberIso (x y : M _⦋0⦌) :
    (rightMappingSpaceIso x y).hom =
      (simplicialOvercategoryPullbackIsoShared (SSet.const y : P ⟶ M) (SSet.const x)).hom := by
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x y).injective
  apply Subtype.ext
  calc
    _ = (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val := by
      simpa only [Category.id_comp] using rightMappingSpaceIso_probe x y (𝟙 _)
    _ = _ := by
      let T := rightMappingSpace x y
      let q : P ⟶ M := SSet.const y
      let b : P ⟶ M := SSet.const x
      change (simplicialOvercategoryHomEquiv q T (𝟙 _ ≫ pullback.fst _ _)).val =
        (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction P).homEquiv T
          (Under.mk q)).symm ((simplicialOvercategoryPullbackIsoShared q b).hom ≫
            pullback.fst _ _)).right
      rw [simplicialOvercategoryPullbackIsoShared_hom_fst,
        simplicialOvercategoryIsoShared_homEquiv, Category.id_comp]

private theorem edgeEndpointRestrictions_compose {y z : M _⦋0⦌} (x : M _⦋0⦌)
    (hy : f.app (op ⦋0⦌) (intervalVertex 0) = y)
    (hz : f.app (op ⦋0⦌) (intervalVertex 1) = z)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const y)
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const z) :
    (L).map (rightMappingRealization.map
      (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) h₀ (SSet.const x)) ≫
        rightMappingComparison x y) ≫ postWhisker (a := x) (hEdgePoint f hy hz) =
    (L).map (rightMappingRealization.map
      (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) h₁ (SSet.const x)) ≫
        rightMappingComparison x z) := by
  subst y z
  simpa only [edgeEndpointRestriction, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]
    using edgeEndpointRestriction_composition f x

private theorem edgeMap_source {y z : M _⦋0⦌} (e : Edge y z) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (intervalVertex 0) = y := by
  have hy := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
  simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] using hy

private theorem edgeMap_target {y z : M _⦋0⦌} (e : Edge y z) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (intervalVertex 1) = z := by
  have hz := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
  simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] using hz

/-- The image of the actual edge as a point of the enriched homotopy mapping object. -/
def homotopyEnrichmentEdge {y z : M _⦋0⦌} (e : Edge y z) :
    𝟙_ H ⟶ (vtx M y ⟶[H] vtx M z) :=
  hEdgePoint (SSet.yonedaEquiv.symm e.edge) (edgeMap_source e) (edgeMap_target e)

set_option backward.isDefEq.respectTransparency false in
/-- Enriched naturality for the two actual vertex components of a simplicial cylinder. -/
theorem homotopyEnrichment_cylinder_naturality {A : SSet.{u}}
    (W : A ⊗ (Δ[1] : SSet.{u}) ⟶ M) (g₀ g₁ : A ⟶ M) (a b : A _⦋0⦌)
    (h₀ : lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ W = g₀)
    (h₁ : lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ W = g₁)
    (ea : Edge (g₀.app (op ⦋0⦌) a) (g₁.app (op ⦋0⦌) a))
    (eb : Edge (g₀.app (op ⦋0⦌) b) (g₁.app (op ⦋0⦌) b))
    (ha : lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ W = SSet.yonedaEquiv.symm ea.edge)
    (hb : lift (SSet.const b) (𝟙 (Δ[1] : SSet.{u})) ≫ W = SSet.yonedaEquiv.symm eb.edge) :
    (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g₀
      (x := a) (y := b) rfl rfl) ≫
        eHomWhiskerLeft H (ForgetEnrichment.of H (C := hC M) (vtx M (g₀.app (op ⦋0⦌) a)))
          (ForgetEnrichment.homOf H (C := hC M) (homotopyEnrichmentEdge eb)) =
      (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g₁
        (x := a) (y := b) rfl rfl) ≫
        eHomWhiskerRight H (ForgetEnrichment.homOf H (C := hC M) (homotopyEnrichmentEdge ea))
          (ForgetEnrichment.of H (C := hC M) (vtx M (g₁.app (op ⦋0⦌) b))) := by
  subst g₀ g₁
  exact cylinder_hNaturality_aux W a b _ _ _ _ (SSet.yonedaEquiv.symm ea.edge)
    (SSet.yonedaEquiv.symm eb.edge) ha hb rfl rfl rfl rfl
    (edgeMap_source ea) (edgeMap_target ea) (edgeMap_source eb) (edgeMap_target eb)

/-- The localized comparison from the shared right mapping space to the
actual mapping object of the Book's enriched homotopy category. -/
def rightMappingSpaceHomotopyComparison (x y : M _⦋0⦌) :
    (L).obj (rightMappingRealization.obj (LeanFormalizations.Quasicategories.rightMappingSpace x y)) ⟶
      (vtx M x ⟶[H] vtx M y) :=
  (L).map (rightMappingRealization.map (rightMappingSpaceIso x y).inv ≫ rightMappingComparison x y)

/-- On a quasicategory, the localized comparison is an isomorphism. -/
theorem isIso_rightMappingSpaceHomotopyComparison [M.Quasicategory] (x y : M _⦋0⦌) :
    IsIso (rightMappingSpaceHomotopyComparison x y) := by
  rw [rightMappingSpaceHomotopyComparison, Functor.map_comp]
  have := isIso_hRightMappingComparison x y
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The shared comparison commutes with the actual right mapping map of an ambient functor. -/
theorem rightMappingSpaceHomotopyComparison_naturality {X Y : SSet.{u}} (g : X ⟶ Y)
    (x y : X _⦋0⦌) :
    (L).map (rightMappingRealization.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y)) ≫
        rightMappingSpaceHomotopyComparison (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y) =
      rightMappingSpaceHomotopyComparison x y ≫
        (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso g
          (x := x) (y := y) rfl rfl) := by
  let i := rightMappingSpaceIso x y
  let j := rightMappingSpaceIso (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)
  have h : LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y ≫ j.inv =
      i.inv ≫ rightMappingSpaceMap g x y := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      rightMappingSpaceIso_naturality g x y]
    exact (i.inv_hom_id_assoc _).symm
  have comm : rightMappingRealization.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y) ≫
        rightMappingRealization.map j.inv ≫
          rightMappingComparison (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y) =
      rightMappingRealization.map i.inv ≫ rightMappingComparison x y ≫
        realizedHomMap coherentRealization coherentRealizationObjectsIso g (x := x) (y := y) rfl rfl := by
    rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, rightMappingComparison_naturality]
  simpa only [rightMappingSpaceHomotopyComparison, Functor.map_comp, Category.assoc] using congrArg (L).map comm

set_option backward.isDefEq.respectTransparency false in
/-- The shared right mapping-space comparison commutes with postcomposition by the original edge. -/
theorem rightMappingSpaceHomotopyComparison_postcompose [M.Quasicategory]
    (x : M _⦋0⦌) {y z : M _⦋0⦌} (e : Edge y z) :
    (L).map (rightMappingRealization.map (rightMappingSpacePostcompose x e)) ≫
      rightMappingSpaceHomotopyComparison x z =
    rightMappingSpaceHomotopyComparison x y ≫
      eHomWhiskerLeft H (ForgetEnrichment.of H (C := hC M) (vtx M x))
        (ForgetEnrichment.homOf H (C := hC M) (X := vtx M y) (Y := vtx M z)
          (homotopyEnrichmentEdge e)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let h₀ : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const y :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)
  let h₁ : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  let r₀ := simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) h₀ (SSet.const x)
  let r₁ := simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) h₁ (SSet.const x)
  let a := simplicialOvercategoryPullbackIsoShared f (SSet.const x : P ⟶ M)
  let s := rightMappingSpaceOverEdgeSection x e
  have sourceRestrict : rightMappingSpaceOverEdgeToSource x e =
      coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2)) h₀ x := by
    unfold rightMappingSpaceOverEdgeToSource LeanFormalizations.Quasicategories.restrictOverVertex
    apply pullback.hom_ext
    · rw [coneFiberRestrictTo_fst (stdSimplex.δ (1 : Fin 2)) h₀ x]
      exact pullback.lift_fst _ _ _
    · rw [coneFiberRestrictTo_snd (stdSimplex.δ (1 : Fin 2)) h₀ x]
      exact pullback.lift_snd _ _ _
  have c₀ : r₀ ≫ (rightMappingSpaceIso x y).hom = a.hom ≫ rightMappingSpaceOverEdgeToSource x e := by
    rw [rightMappingSpaceIso_eq_fiberIso, sourceRestrict]
    exact overcategoryFiberRestrict_comp_isoShared _ h₀ x
  have c₁ : r₁ ≫ (rightMappingSpaceIso x z).hom = a.hom ≫ rightMappingSpaceOverEdgeToTarget x e := by
    rw [rightMappingSpaceIso_eq_fiberIso,
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    exact overcategoryFiberRestrict_comp_isoShared _ h₁ x
  have s₀ : (s ≫ a.inv) ≫ r₀ = (rightMappingSpaceIso x y).inv := by
    apply (cancel_mono (rightMappingSpaceIso x y).hom).1
    rw [Category.assoc, c₀, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    exact rightMappingSpaceOverEdgeSection_comp x e
  have s₁ : (s ≫ a.inv) ≫ r₁ = rightMappingSpacePostcompose x e ≫ (rightMappingSpaceIso x z).inv := by
    apply (cancel_mono (rightMappingSpaceIso x z).hom).1
    rw [Category.assoc, c₁, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl
  have h := edgeEndpointRestrictions_compose f x (edgeMap_source e) (edgeMap_target e) h₀ h₁
  change (L).map (rightMappingRealization.map r₀ ≫ rightMappingComparison x y) ≫
      postWhisker (a := x) (homotopyEnrichmentEdge e) =
    (L).map (rightMappingRealization.map r₁ ≫ rightMappingComparison x z) at h
  calc
    _ = (L).map (rightMappingRealization.map ((s ≫ a.inv) ≫ r₁) ≫
          rightMappingComparison x z) := by
      rw [s₁]
      simp only [rightMappingSpaceHomotopyComparison, Functor.map_comp, Category.assoc]
    _ = (L).map (rightMappingRealization.map ((s ≫ a.inv) ≫ r₀) ≫
          rightMappingComparison x y) ≫ postWhisker (a := x) (homotopyEnrichmentEdge e) := by
      simpa only [Functor.map_comp, Category.assoc] using
        (congrArg ((L).map (rightMappingRealization.map (s ≫ a.inv)) ≫ ·) h).symm
    _ = _ := by rw [s₀, rightMappingSpaceHomotopyComparison, postWhisker]

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingSpacePostcompose_iff_cartesianEdgeFiberSquareTop
    [M.Quasicategory] (x : M _⦋0⦌) {y z : M _⦋0⦌} (e : Edge y z) :
    HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareTop (SSet.yonedaEquiv.symm e.edge) (SSet.const x)) ↔
      IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let hz : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  let a := simplicialOvercategoryPullbackIsoShared f (SSet.const x : P ⟶ M)
  let b := (simplicialOvercategoryFiberCongr hz rfl) ≪≫
    simplicialOvercategoryPullbackIsoShared (SSet.const z : P ⟶ M) (SSet.const x : P ⟶ M)
  have hc : cartesianEdgeFiberSquareTop f (SSet.const x) ≫ (simplicialOvercategoryFiberCongr hz rfl).hom =
      simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) hz (SSet.const x) := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom, cartesianEdgeFiberSquareTop,
      simplicialOvercategoryFiberHomEquiv_restrict_self, simplicialOvercategoryFiberHomEquiv_restrict_self]
  have hcomm : cartesianEdgeFiberSquareTop f (SSet.const x) ≫ b.hom =
      a.hom ≫ rightMappingSpaceOverEdgeToTarget x e := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo,
      Iso.trans_hom, ← Category.assoc, hc]
    exact overcategoryFiberRestrict_comp_isoShared _ hz x
  have := kanComplex_simplicialOvercategoryFiber f (SSet.const (X := P) x)
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f) (SSet.const (X := P) x)
  have hA : IsIso (toKanHomotopyCategory.map a.hom) := inferInstance
  have hB : IsIso (toKanHomotopyCategory.map b.hom) := inferInstance
  have hS : IsIso (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e)) := by
    apply LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    apply SSet.categoricalEquivalence_of_rlp_monomorphisms
    exact LeanFormalizations.Quasicategories.rlp_rightMappingSpaceOverEdgeToSource x e
  have hsec : IsIso (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeSection x e)) := by
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource x e)),
      ← Functor.map_comp, rightMappingSpaceOverEdgeSection_comp, toKanHomotopyCategory.map_id]
    infer_instance
  change HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop f (SSet.const x)) ↔ _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map b.hom),
    ← Functor.map_comp, hcomm, Functor.map_comp, isIso_comp_left_iff,
    rightMappingSpacePostcompose, Functor.map_comp, isIso_comp_left_iff]

/-- The Cartesian test using the actual shared right mapping spaces of the total space
at vertices over zero. -/
theorem isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose (p : M ⟶ Δ[1])
    [InnerFibration p] {y z : M _⦋0⦌} (e : Edge y z)
    (he : SSet.yonedaEquiv.symm e.edge ≫ p = 𝟙 _) :
    letI : M.Quasicategory := quasicategory_of_innerFibration p
    IsPCartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ x : M _⦋0⦌, p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 →
        IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  let : M.Quasicategory := quasicategory_of_innerFibration p
  have hzero (x : M _⦋0⦌) :
      (SSet.const x : P ⟶ M) ≫ p = stdSimplex.δ (1 : Fin 2) ↔
      p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 := by
    rw [SSet.const_comp, stdSimplex.δ_one_eq_const]
    exact ⟨fun h ↦ by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h,
      congrArg SSet.const⟩
  rw [isPCartesianEdge_iff_intervalTop _ _ he]
  constructor
  · intro h x hx
    exact (rightMappingSpacePostcompose_iff_cartesianEdgeFiberSquareTop x e).1
      (h (SSet.const x) ((hzero x).2 hx))
  · intro h x hx
    obtain ⟨v, rfl⟩ := (SSet.yonedaEquiv (X := M) (n := ⦋0⦌)).symm.surjective x
    rw [SSet.yonedaEquiv_symm_zero] at hx ⊢
    exact (rightMappingSpacePostcompose_iff_cartesianEdgeFiberSquareTop v e).2
      (h v ((hzero v).1 hx))

private theorem isIso_postWhisker_iff_intervalTop [M.Quasicategory] (x : M _⦋0⦌) :
    IsIso (postWhisker (a := x) (hEdgePoint f rfl rfl)) ↔
      HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop f (SSet.const x)) := by
  let d (i : Fin 2) := f.app (op ⦋0⦌) (intervalVertex i)
  have hSource : IsIso (mainH.map (edgeEndpointRestriction f x 0)) := by
    rw [edgeEndpointRestriction_eq f x 0 (stdSimplex.δ (1 : Fin 2)) stdSimplex.δ_one_eq_const,
      Functor.map_comp]
    have := isIso_sourceRestriction f (SSet.const x)
    infer_instance
  have hCompare (i : Fin 2) := isIso_hRightMappingComparison x (d i)
  have hQ := (isIso_hLocalized_rightMappingRealization_iff (edgeEndpointRestriction f x 0)).2 hSource
  have hQ' : IsIso ((L).map (rightMappingRealization.map (edgeEndpointRestriction f x 0) ≫
      rightMappingComparison x (d 0))) := by
    rw [Functor.map_comp]
    infer_instance
  rw [← isIso_comp_left_iff ((L).map (rightMappingRealization.map (edgeEndpointRestriction f x 0) ≫
    rightMappingComparison x (d 0))), edgeEndpointRestriction_composition, Functor.map_comp,
    isIso_comp_right_iff, isIso_hLocalized_rightMappingRealization_iff]
  rw [edgeEndpointRestriction_eq f x 1 (stdSimplex.δ (0 : Fin 2)) stdSimplex.δ_zero_eq_const,
    Functor.map_comp, isIso_comp_right_iff]
  have := kanComplex_simplicialOvercategoryFiber f (SSet.const (X := P) x)
  have := kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ f) (SSet.const (X := P) x)
  exact isIso_mainH_map_iff _

private theorem isIso_hMap_correspondenceSourceInclusion [InnerFibration p]
    (u v : (correspondenceSourceFiber p) _⦋0⦌) :
    IsIso (hMap (correspondenceSourceInclusion p) (a := u) (b := v) rfl rfl) := by
  let j := correspondenceSourceInclusion p
  have : (correspondenceSourceFiber p).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p intervalZero)
  have : M.Quasicategory := quasicategory_of_innerFibration p
  have := isIso_rightMappingSpaceMap_correspondenceSourceInclusion p u v
  have := isIso_hRightMappingComparison u v
  have := isIso_hRightMappingComparison (j.app (op ⦋0⦌) u) (j.app (op ⦋0⦌) v)
  have h := congrArg mainH.map (rightMappingComparison_naturality j u v)
  rw [Functor.map_comp, Functor.map_comp] at h
  have eq := isIso_comp_left_iff (mainH.map (rightMappingComparison u v))
    (hMap j (a := u) (b := v) rfl rfl)
  apply eq.mp
  rw [← h]
  infer_instance

/-- Include the mapping object of the literal initial fiber into the total H-enriched homotopy
category, then compose with the image of the given interval edge. -/
def cartesianCorrespondencePostcompose (hf : f ≫ p = 𝟙 Δ[1])
    (u : (correspondenceSourceFiber p) _⦋0⦌) :
    (vtx (correspondenceSourceFiber p) u ⟶[H]
      vtx (correspondenceSourceFiber p) (correspondenceSourceVertex p f hf)) ⟶
    (vtx M ((correspondenceSourceInclusion p).app (op ⦋0⦌) u) ⟶[H]
      vtx M (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  hMap (correspondenceSourceInclusion p) rfl (correspondenceSourceVertex_inclusion p f hf) ≫
    postWhisker (hEdgePoint f rfl rfl)

/-- The comparison is the localized hom map of the strict-fiber inclusion followed by
enriched postcomposition with the image of the actual edge. -/
theorem cartesianCorrespondencePostcompose_eq (hf : f ≫ p = 𝟙 Δ[1])
    (u : (correspondenceSourceFiber p) _⦋0⦌) :
    cartesianCorrespondencePostcompose p f hf u =
      (L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (correspondenceSourceInclusion p) (x := u) (y := correspondenceSourceVertex p f hf)
        rfl (correspondenceSourceVertex_inclusion p f hf)) ≫
      eHomWhiskerLeft H
        (ForgetEnrichment.of H (C := hC M) (vtx M ((correspondenceSourceInclusion p).app (op ⦋0⦌) u)))
        (ForgetEnrichment.homOf H (C := hC M) (SimplicialMap.homotopyEnrichmentEdge f)) :=
  (rfl)

/-- **HTT Lemma 5.2.2.10.** For an inner fibration over the standard interval, an edge over the
nondegenerate base edge is Cartesian exactly when composition with its image in the H-enriched
homotopy category induces an isomorphism from each mapping object of the strict initial fiber
into its source to the mapping object of the total space into its target. The target is the
image of `correspondenceTargetVertex` from the literal final fiber. -/
theorem isPCartesianEdge_iff_isIso_cartesianCorrespondencePostcompose [InnerFibration p]
    (hf : f ≫ p = 𝟙 Δ[1]) :
    IsPCartesianEdge p f ↔ ∀ u, IsIso (cartesianCorrespondencePostcompose p f hf u) := by
  have : M.Quasicategory := quasicategory_of_innerFibration p
  have test (u : (correspondenceSourceFiber p) _⦋0⦌) :
      IsIso (cartesianCorrespondencePostcompose p f hf u) ↔
        HasSimplicialHomotopyInverse (cartesianEdgeFiberSquareTop f (correspondenceTestSource p u)) := by
    have hj := isIso_hMap_correspondenceSourceInclusion p u (correspondenceSourceVertex p f hf)
    have : IsIso (hMap (correspondenceSourceInclusion p) (a := u)
        (b := correspondenceSourceVertex p f hf) rfl (correspondenceSourceVertex_inclusion p f hf)) := by
      unfold hMap realizedHomMap homMap at hj ⊢
      rw [Functor.map_comp, isIso_comp_right_iff] at hj ⊢
      exact hj
    rw [cartesianCorrespondencePostcompose, isIso_comp_left_iff]
    exact isIso_postWhisker_iff_intervalTop f _
  rw [isPCartesianEdge_iff_intervalTop p f hf]
  constructor
  · intro h u
    exact (test u).2 (h _ (correspondenceSourceInclusion_vertex p u))
  · intro h x hx
    obtain ⟨u, rfl⟩ := exists_correspondenceSourceVertexLift p x hx
    exact (test u).1 (h u)

end
end HigherToposTheory
