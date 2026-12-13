module

public import HigherToposTheory.Chapter1.GeometricHomotopyComparison
public import HigherToposTheory.Chapter1.GeometricFunctorInvariance
public import HigherToposTheory.Chapter1.SingularOrdinaryComparison

/-!
# Realization and singularization of enriched functors

Geometric realization and singularization both preserve and reflect the
full faithfulness and essential surjectivity predicates of
[HTT Definition 1.2.10.1 and Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
The comparison of the two localizations gives the map-level test. The
geometric unit of the realization–singular adjunction compares the
ordinary homotopy actions of a simplicial functor and its realization.

The canonical monoidal localization squares give identity-on-objects
enriched comparisons with strict inverses
([HTT §1.1.4, p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37)).
For a simplicial set, use these comparisons on the H-enrichment of its
actual coherent realization, as in
[HTT Definition 1.1.5.14 and Remark 1.1.5.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43).
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory SSet
open CategoryTheory.Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Realize each hom object in CG, retaining the original objects. -/
@[expose]
def cgRealizationEnrichment (C : Type v) [EnrichedCategory SSet.{u} C] : TopologicalCategory.{u, v} :=
  { Obj := TransportEnrichment cgGeometricRealization.{u} C
    enrichment := inferInstance }

/-- Realize the actual hom maps of a simplicial functor. -/
abbrev cgRealizationEnrichedFunctor {C : Type v} {D : Type w}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (cgRealizationEnrichment C) (cgRealizationEnrichment D) :=
  enrichedFunctorTransport (C := C) (D := D) cgGeometricRealization F

namespace TopologicalCategory

variable {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}

/-- Taking singular complexes preserves and reflects the H-valued hom test on the actual functor. -/
theorem isFullyFaithful_iff_singular (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    IsFullyFaithful F ↔ SimplicialFunctor.IsFullyFaithful (enrichedFunctorTransport cgSingular F) := by
  rw [isFullyFaithful_iff, SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory]
  exact forall_congr' fun x => forall_congr' fun y => isIso_localizedMap_iff_singular (F.map x y)

/-- Singular enrichment preserves and reflects geometric enriched equivalence. -/
theorem isGeometricEquivalence_iff_singular (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) ↔
      EnrichedEquivalence.IsEquivalence
        (simplicialGeometricHomotopyFunctor (enrichedFunctorTransport cgSingular F)) := by
  rw [isGeometricEquivalence_iff, SimplicialFunctor.isGeometricEquivalence_iff]
  exact and_congr (isFullyFaithful_iff_singular F) (isEssentiallySurjective_iff_singular F)

end TopologicalCategory

local notation "R" => cgGeometricRealization
local notation "S" => cgSingular
local notation "η" => cgGeometricRealizationAdjunction.unit

/-- The actual unit on homs gives a simplicial functor to the singular realization. -/
@[expose]
def cgEnrichmentUnit (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SSet.{u} C (singularEnrichment (cgRealizationEnrichment C)) where
  obj x := x
  map x y := (η).app (x ⟶[SSet.{u}] y)
  map_id x := by
    change eId SSet.{u} x ≫ (η).app (x ⟶[SSet.{u}] x) =
      ε S ≫ (S).map (ε R ≫ (R).map (eId SSet.{u} x))
    rw [Functor.map_comp, ← Category.assoc, ← comp_ε]
    have h : ε (R ⋙ S) = (η).app (𝟙_ SSet.{u}) := by
      simpa only [id_ε, Category.id_comp] using (NatTrans.IsMonoidal.unit (τ := η)).symm
    rw [h]
    exact (η).naturality (eId SSet.{u} x)
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ (η).app (x ⟶[SSet.{u}] z) =
      (((η).app (x ⟶[SSet.{u}] y)) ⊗ₘ ((η).app (y ⟶[SSet.{u}] z))) ≫
        μ S _ _ ≫ (S).map (μ R _ _ ≫ (R).map (eComp SSet.{u} x y z))
    rw [Functor.map_comp, ← Category.assoc (μ S _ _), ← comp_μ]
    have h : ((η).app (x ⟶[SSet.{u}] y) ⊗ₘ (η).app (y ⟶[SSet.{u}] z)) ≫ μ (R ⋙ S) _ _ =
        (η).app ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) := by
      simpa only [id_μ, Category.id_comp] using
        (NatTrans.IsMonoidal.tensor (τ := η) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).symm
    rw [← Category.assoc, h]
    exact (η).naturality (eComp SSet.{u} x y z)

/-- On each enriched hom the unit is the actual simplicial weak equivalence. -/
theorem cgEnrichmentUnit_isGeometricEquivalence (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor (cgEnrichmentUnit C)) := by
  apply (EnrichedEquivalence.isEquivalence_iff _).mpr
  refine ⟨fun x y => ?_, ⟨fun y => ?_⟩⟩
  · exact Localization.inverts toSimplicialGeometricHomotopyCategory simplicialGeometricWeakEquivalences _
      (cgGeometricRealization_unit_weakEquivalence ((show C from x) ⟶[SSet.{u}] (show C from y)))
  · exact ⟨ForgetEnrichment.of _ (show C from y), ⟨Iso.refl y⟩⟩

/-- The enriched unit is natural on the actual simplicial functor action. -/
theorem cgEnrichmentUnit_naturality {C : Type v} {D : Type w}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) :
    (cgEnrichmentUnit C).comp SSet.{u} (enrichedFunctorTransport S (cgRealizationEnrichedFunctor F)) =
      F.comp SSet.{u} (cgEnrichmentUnit D) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) ?_
  intro x y
  change ((η).app (x ⟶[SSet.{u}] y) ≫ (R ⋙ S).map (F.map x y)) ≫ 𝟙 _ =
    F.map x y ≫ (η).app (F.obj x ⟶[SSet.{u}] F.obj y)
  exact (Category.comp_id _).trans ((η).naturality (F.map x y)).symm

namespace SimplicialFunctor

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

/-- HTT Definition 1.1.4.4, equivalence after applying the simplicial H-enrichment. -/
abbrev IsGeometricEquivalence (F : EnrichedFunctor SSet.{u} C D) : Prop :=
  EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor F)

/-- Realization preserves and reflects both equivalence predicates for an actual simplicial functor. -/
theorem cgRealizationEnrichedFunctor_iff (F : EnrichedFunctor SSet.{u} C D) :
    (IsFullyFaithful F ↔ TopologicalCategory.IsFullyFaithful (cgRealizationEnrichedFunctor F)) ∧
      (IsEssentiallySurjective F ↔
        TopologicalCategory.IsEssentiallySurjective (cgRealizationEnrichedFunctor F)) := by
  let G := cgRealizationEnrichedFunctor F
  have h₁ := precomp_geometricEquivalence_iff (cgEnrichmentUnit C) (enrichedFunctorTransport S G)
    (cgEnrichmentUnit_isGeometricEquivalence C)
  have h₂ := postcomp_geometricEquivalence_iff F (cgEnrichmentUnit D) (cgEnrichmentUnit_isGeometricEquivalence D)
  rw [show (cgEnrichmentUnit C).comp SSet.{u} (enrichedFunctorTransport S G) =
    F.comp SSet.{u} (cgEnrichmentUnit D) from cgEnrichmentUnit_naturality F] at h₁
  exact ⟨h₂.1.symm.trans (h₁.1.trans (TopologicalCategory.isFullyFaithful_iff_singular G).symm),
    h₂.2.symm.trans (h₁.2.trans (TopologicalCategory.isEssentiallySurjective_iff_singular G).symm)⟩

/-- Geometric realization preserves and reflects geometric enriched equivalence. -/
theorem isGeometricEquivalence_iff_realization (F : EnrichedFunctor SSet.{u} C D) :
    EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor F) ↔
      EnrichedEquivalence.IsEquivalence
        (geometricHomotopyFunctor (cgRealizationEnrichedFunctor F)) := by
  rw [isGeometricEquivalence_iff, TopologicalCategory.isGeometricEquivalence_iff]
  exact and_congr (cgRealizationEnrichedFunctor_iff F).1 (cgRealizationEnrichedFunctor_iff F).2

end SimplicialFunctor

namespace SimplicialMap

/-- The H-enriched homotopy category of a simplicial set in HTT Definition 1.1.5.14. -/
abbrev homotopyEnrichment (X : SSet.{u}) :=
  simplicialGeometricHomotopyEnrichment (coherentRealization.obj X)

/-- The object of the H-enriched homotopy category labeled by an original vertex. -/
abbrev homotopyEnrichmentVertex (X : SSet.{u}) (x : X _⦋0⦌) : homotopyEnrichment X :=
  RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x

/-- The enriched hom of two original vertices is the localization of their actual coherent hom. -/
theorem homotopyEnrichment_hom {X : SSet.{u}} (x y : X _⦋0⦌) :
    (homotopyEnrichmentVertex X x ⟶[SimplicialGeometricHomotopyCategory.{u}] homotopyEnrichmentVertex X y) =
      toSimplicialGeometricHomotopyCategory.obj
        (RightMappingComparison.realizedHom coherentRealization coherentRealizationObjectsIso x y) :=
  rfl

/-- Apply H-enrichment to the actual coherent realization of a simplicial map. -/
abbrev homotopyEnrichedFunctor {X Y : SSet.{u}} (f : X ⟶ Y) :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u} (homotopyEnrichment X) (homotopyEnrichment Y) :=
  simplicialGeometricHomotopyFunctor (coherentRealization.map f)

/-- Categorical equivalence in HTT Definition 1.1.5.14. -/
abbrev IsCategoricalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  EnrichedEquivalence.IsEquivalence (homotopyEnrichedFunctor f)

/-- The simplicial-category criterion in HTT Remark 1.1.5.17. -/
theorem isCategoricalEquivalence_iff_simplicial {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsCategoricalEquivalence f ↔ SimplicialFunctor.IsGeometricEquivalence (coherentRealization.map f) :=
  Iff.rfl

/-- The realized topological-category criterion in HTT Remark 1.1.5.17. -/
theorem isCategoricalEquivalence_iff_topological {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsCategoricalEquivalence f ↔ EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor (cgRealizationEnrichedFunctor (coherentRealization.map f))) :=
  SimplicialFunctor.isGeometricEquivalence_iff_realization (coherentRealization.map f)

end SimplicialMap

section LocalizationSquares

variable {V : Type*} {W₁ : Type*} {W₂ : Type*} {U : Type*}
  [Category* V] [MonoidalCategory V] [Category* W₁] [MonoidalCategory W₁]
  [Category* W₂] [MonoidalCategory W₂] [Category* U] [MonoidalCategory U]
  {F₁ : V ⥤ W₁} {G₁ : W₁ ⥤ U} {F₂ : V ⥤ W₂} {G₂ : W₂ ⥤ U}
  [F₁.LaxMonoidal] [G₁.LaxMonoidal] [F₂.LaxMonoidal] [G₂.LaxMonoidal]

/-- A monoidal comparison of composite base functors acts on each hom of the
two successive changes of enrichment and keeps the original objects. -/
@[expose]
def compareSuccessiveEnrichments (α : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂) [α.IsMonoidal]
    (C : Type v) [EnrichedCategory V C] :
    EnrichedFunctor U (TransportEnrichment G₁ (TransportEnrichment F₁ C))
      (TransportEnrichment G₂ (TransportEnrichment F₂ C)) where
  obj x := x
  map x y := α.app ((show C from x) ⟶[V] (show C from y))
  map_id x := by
    change C at x
    let i := eId V x
    change (ε G₁ ≫ G₁.map (ε F₁ ≫ F₁.map i)) ≫ α.app _ =
      ε G₂ ≫ G₂.map (ε F₂ ≫ F₂.map i)
    simp only [Functor.map_comp, ← Category.assoc]
    rw [← comp_ε F₁ G₁, ← comp_ε F₂ G₂]
    change (ε (F₁ ⋙ G₁) ≫ (F₁ ⋙ G₁).map i) ≫ α.app _ = ε (F₂ ⋙ G₂) ≫ (F₂ ⋙ G₂).map i
    rw [Category.assoc, α.naturality, ← Category.assoc, NatTrans.IsMonoidal.unit]
  map_comp x y z := by
    change C at x y z
    let m := eComp V x y z
    let a := x ⟶[V] y
    let b := y ⟶[V] z
    change (μ G₁ _ _ ≫ G₁.map (μ F₁ a b ≫ F₁.map m)) ≫ α.app _ =
      (α.app a ⊗ₘ α.app b) ≫ μ G₂ _ _ ≫ G₂.map (μ F₂ a b ≫ F₂.map m)
    simp only [Functor.map_comp, ← Category.assoc]
    rw [← comp_μ F₁ G₁,
      Category.assoc (α.app a ⊗ₘ α.app b) (μ G₂ _ _) (G₂.map (μ F₂ a b)), ← comp_μ F₂ G₂]
    change (μ (F₁ ⋙ G₁) a b ≫ (F₁ ⋙ G₁).map m) ≫ α.app _ =
      ((α.app a ⊗ₘ α.app b) ≫ μ (F₂ ⋙ G₂) a b) ≫ (F₂ ⋙ G₂).map m
    rw [Category.assoc, α.naturality, ← Category.assoc, NatTrans.IsMonoidal.tensor]

private theorem compareSuccessiveEnrichments_isEquivalence (e : F₁ ⋙ G₁ ≅ F₂ ⋙ G₂) [e.hom.IsMonoidal]
    (C : Type v) [EnrichedCategory V C] :
    EnrichedEquivalence.IsEquivalence (compareSuccessiveEnrichments e.hom C) := by
  apply (EnrichedEquivalence.isEquivalence_iff _).mpr
  refine ⟨fun x y => ?_, ⟨fun y => ⟨ForgetEnrichment.of U (show TransportEnrichment G₁
    (TransportEnrichment F₁ C) from y), ⟨Iso.refl y⟩⟩⟩⟩
  change IsIso (e.hom.app ((show C from x) ⟶[V] (show C from y)))
  infer_instance

private theorem compareSuccessiveEnrichments_comp_inverse (e : F₁ ⋙ G₁ ≅ F₂ ⋙ G₂) [e.hom.IsMonoidal]
    (C : Type v) [EnrichedCategory V C] :
    (compareSuccessiveEnrichments e.hom C).comp U (compareSuccessiveEnrichments e.inv C) =
      EnrichedFunctor.id U (TransportEnrichment G₁ (TransportEnrichment F₁ C)) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) ?_
  intro x y
  change C at x y
  change (e.hom.app (x ⟶[V] y) ≫ e.inv.app (x ⟶[V] y)) ≫ 𝟙 _ = 𝟙 _
  exact (Category.comp_id _).trans (e.hom_inv_id_app _)

private theorem compareSuccessiveEnrichments_naturality
    (α : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂) [α.IsMonoidal]
    {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D] (F : EnrichedFunctor V C D) :
    (compareSuccessiveEnrichments α C).comp U (enrichedFunctorTransport G₂ (enrichedFunctorTransport F₂ F)) =
      (enrichedFunctorTransport G₁ (enrichedFunctorTransport F₁ F)).comp U (compareSuccessiveEnrichments α D) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) ?_
  intro x y
  change C at x y
  change (α.app (x ⟶[V] y) ≫ (F₂ ⋙ G₂).map (F.map x y)) ≫ 𝟙 _ =
    (F₁ ⋙ G₁).map (F.map x y) ≫ α.app (F.obj x ⟶[V] F.obj y)
  exact (Category.comp_id _).trans (α.naturality (F.map x y)).symm

end LocalizationSquares

/-- The singular localization square on the H-enrichment of a topological category. -/
@[expose]
def geometricSingularComparison (C : TopologicalCategory.{u, v}) :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u}
      (TransportEnrichment cgSingularOnHomotopyCategory (geometricHomotopyEnrichment C))
      (simplicialGeometricHomotopyEnrichment (singularEnrichment C)) :=
  compareSuccessiveEnrichments cgSingularLocalizationIso.hom C

/-- Each hom map is the canonical singular comparison on the original hom object. -/
theorem geometricSingularComparison_map {C : TopologicalCategory.{u, v}} (x y : C) :
    (geometricSingularComparison C).map x y =
      cgSingularLocalizationIso.hom.app (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) :=
  rfl

/-- The singular comparison is an equivalence of the H-enrichments. -/
theorem geometricSingularComparison_isEquivalence (C : TopologicalCategory.{u, v}) :
    EnrichedEquivalence.IsEquivalence (geometricSingularComparison C) :=
  compareSuccessiveEnrichments_isEquivalence cgSingularLocalizationIso C

/-- The inverse of the singular comparison uses the inverse monoidal square. -/
@[expose]
def geometricSingularComparisonInverse (C : TopologicalCategory.{u, v}) :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u}
      (simplicialGeometricHomotopyEnrichment (singularEnrichment C))
      (TransportEnrichment cgSingularOnHomotopyCategory (geometricHomotopyEnrichment C)) :=
  compareSuccessiveEnrichments cgSingularLocalizationIso.inv C

/-- The singular comparison and its inverse compose to the enriched identities. -/
theorem geometricSingularComparison_inverse (C : TopologicalCategory.{u, v}) :
    (geometricSingularComparison C).comp _ (geometricSingularComparisonInverse C) = EnrichedFunctor.id _ _ ∧
      (geometricSingularComparisonInverse C).comp _ (geometricSingularComparison C) = EnrichedFunctor.id _ _ := by
  have : cgSingularLocalizationIso.{u}.symm.hom.IsMonoidal :=
    inferInstanceAs cgSingularLocalizationIso.{u}.inv.IsMonoidal
  exact ⟨compareSuccessiveEnrichments_comp_inverse cgSingularLocalizationIso C,
    compareSuccessiveEnrichments_comp_inverse cgSingularLocalizationIso.symm C⟩

/-- The singular comparison intertwines the two actual localized enriched functors. -/
theorem geometricSingularComparison_naturality {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    (geometricSingularComparison C).comp _
      (simplicialGeometricHomotopyFunctor (enrichedFunctorTransport cgSingular F)) =
    (enrichedFunctorTransport cgSingularOnHomotopyCategory (geometricHomotopyFunctor F)).comp _
      (geometricSingularComparison D) :=
  compareSuccessiveEnrichments_naturality cgSingularLocalizationIso.hom F

/-- The realization localization square on the H-enrichment of a simplicial category. -/
@[expose]
def geometricRealizationComparison (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor GeometricHomotopyCategory.{u}
      (TransportEnrichment cgRealizationOnHomotopyCategory (simplicialGeometricHomotopyEnrichment C))
      (geometricHomotopyEnrichment (cgRealizationEnrichment C)) :=
  compareSuccessiveEnrichments cgRealizationLocalizationIso.hom C

/-- Each hom map is the canonical realization comparison on the original hom object. -/
theorem geometricRealizationComparison_map {C : Type v} [EnrichedCategory SSet.{u} C] (x y : C) :
    (geometricRealizationComparison C).map x y = cgRealizationLocalizationIso.hom.app (x ⟶[SSet.{u}] y) :=
  rfl

/-- The realization comparison is an equivalence of the H-enrichments. -/
theorem geometricRealizationComparison_isEquivalence (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedEquivalence.IsEquivalence (geometricRealizationComparison C) :=
  compareSuccessiveEnrichments_isEquivalence cgRealizationLocalizationIso C

/-- The inverse of the realization comparison uses the inverse monoidal square. -/
@[expose]
def geometricRealizationComparisonInverse (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor GeometricHomotopyCategory.{u}
      (geometricHomotopyEnrichment (cgRealizationEnrichment C))
      (TransportEnrichment cgRealizationOnHomotopyCategory (simplicialGeometricHomotopyEnrichment C)) :=
  compareSuccessiveEnrichments cgRealizationLocalizationIso.inv C

/-- The realization comparison and its inverse compose to the enriched identities. -/
theorem geometricRealizationComparison_inverse (C : Type v) [EnrichedCategory SSet.{u} C] :
    (geometricRealizationComparison C).comp _ (geometricRealizationComparisonInverse C) = EnrichedFunctor.id _ _ ∧
      (geometricRealizationComparisonInverse C).comp _ (geometricRealizationComparison C) = EnrichedFunctor.id _ _ := by
  have : cgRealizationLocalizationIso.{u}.symm.hom.IsMonoidal :=
    inferInstanceAs cgRealizationLocalizationIso.{u}.inv.IsMonoidal
  exact ⟨compareSuccessiveEnrichments_comp_inverse cgRealizationLocalizationIso C,
    compareSuccessiveEnrichments_comp_inverse cgRealizationLocalizationIso.symm C⟩

/-- The realization comparison intertwines the two actual localized enriched functors. -/
theorem geometricRealizationComparison_naturality {C : Type v} {D : Type w}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) :
    (geometricRealizationComparison C).comp _ (geometricHomotopyFunctor (cgRealizationEnrichedFunctor F)) =
    (enrichedFunctorTransport cgRealizationOnHomotopyCategory (simplicialGeometricHomotopyFunctor F)).comp _
      (geometricRealizationComparison D) :=
  compareSuccessiveEnrichments_naturality cgRealizationLocalizationIso.hom F

end

end HigherToposTheory
