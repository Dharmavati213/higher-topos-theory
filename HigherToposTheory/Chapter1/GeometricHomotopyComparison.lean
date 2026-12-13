module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# The simplicial and topological presentations of H

The geometric realization–singular adjunction descends to the actual
localizations at geometric weak equivalences. The unit and counit of the
descended adjunction are invertible, giving the two presentations of H in
[HTT §1.1.4, p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37).
Naturality of the two localization comparisons then relates the
invertibility of the actual maps used in
[Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

noncomputable section

local notation "Qₛ" => toSimplicialGeometricHomotopyCategory
local notation "Qₜ" => toGeometricHomotopyCategory
local notation "Wₛ" => simplicialGeometricWeakEquivalences
local notation "Wₜ" => cgWeakEquivalences

/-- Actual CG realization descended to the geometric localizations. -/
@[expose]
def cgRealizationOnHomotopyCategory :
    SimplicialGeometricHomotopyCategory.{u} ⥤ GeometricHomotopyCategory.{u} :=
  Localization.lift (cgGeometricRealization ⋙ Qₜ)
    (fun _ _ f hf => Localization.inverts Qₜ Wₜ _
      ((cgGeometricRealization_weakEquivalence_iff f).mpr hf)) Qₛ

/-- Actual CG singularization descended to the geometric localizations. -/
@[expose]
def cgSingularOnHomotopyCategory :
    GeometricHomotopyCategory.{u} ⥤ SimplicialGeometricHomotopyCategory.{u} :=
  Localization.lift (cgSingular ⋙ Qₛ)
    (fun _ _ f hf => Localization.inverts Qₛ Wₛ _
      ((cgSingular_weakEquivalence_iff f).mpr hf)) Qₜ

instance : Localization.Lifting Qₛ Wₛ (cgGeometricRealization.{u} ⋙ Qₜ) cgRealizationOnHomotopyCategory :=
  Localization.liftingLift _ _ _

instance : Localization.Lifting Qₜ Wₜ (cgSingular.{u} ⋙ Qₛ) cgSingularOnHomotopyCategory :=
  Localization.liftingLift _ _ _

/-- The localization square for the actual geometric realization. -/
def cgRealizationLocalizationIso :
    Qₛ ⋙ cgRealizationOnHomotopyCategory.{u} ≅ cgGeometricRealization ⋙ Qₜ :=
  Localization.Lifting.iso Qₛ Wₛ _ _

/-- The localization square for the actual geometric singular functor. -/
def cgSingularLocalizationIso :
    Qₜ ⋙ cgSingularOnHomotopyCategory.{u} ≅ cgSingular ⋙ Qₛ :=
  Localization.Lifting.iso Qₜ Wₜ _ _

instance : cgRealizationOnHomotopyCategory.{u}.Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp Qₛ Wₛ _ (cgGeometricRealization ⋙ Qₜ)

instance : cgSingularOnHomotopyCategory.{u}.Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp Qₜ Wₜ _ (cgSingular ⋙ Qₛ)

instance : cgRealizationLocalizationIso.{u}.hom.IsMonoidal :=
  Localization.Monoidal.lifting_isMonoidal Qₛ Wₛ _ (cgGeometricRealization ⋙ Qₜ)

instance : cgSingularLocalizationIso.{u}.hom.IsMonoidal :=
  Localization.Monoidal.lifting_isMonoidal Qₜ Wₜ _ (cgSingular ⋙ Qₛ)

instance : CatCommSq cgGeometricRealization.{u} Qₛ Qₜ cgRealizationOnHomotopyCategory :=
  ⟨cgRealizationLocalizationIso.symm⟩

instance : CatCommSq cgSingular.{u} Qₜ Qₛ cgSingularOnHomotopyCategory :=
  ⟨cgSingularLocalizationIso.symm⟩

/-- The descended adjunction is induced by the actual CG realization and singular adjunction. -/
def geometricHomotopyCategoryAdjunction :
    cgRealizationOnHomotopyCategory.{u} ⊣ cgSingularOnHomotopyCategory.{u} :=
  cgGeometricRealizationAdjunction.localization Qₛ Wₛ Qₜ Wₜ _ _

/-- The unit on a localized simplicial set, expressed using the actual unit before localization. -/
theorem geometricHomotopyCategory_unit_app (X : SSet.{u}) :
    geometricHomotopyCategoryAdjunction.unit.app ((Qₛ).obj X) =
      (Qₛ).map (cgGeometricRealizationAdjunction.unit.app X) ≫
        cgSingularLocalizationIso.inv.app (cgGeometricRealization.obj X) ≫
          cgSingularOnHomotopyCategory.map (cgRealizationLocalizationIso.inv.app X) :=
  cgGeometricRealizationAdjunction.localization_unit_app Qₛ Wₛ Qₜ Wₜ _ _ X

/-- The counit on a localized CG space, expressed using actual evaluation before localization. -/
theorem geometricHomotopyCategory_counit_app (X : CompactlyGeneratedWeakHausdorff.{u}) :
    geometricHomotopyCategoryAdjunction.counit.app ((Qₜ).obj X) =
      cgRealizationOnHomotopyCategory.map (cgSingularLocalizationIso.hom.app X) ≫
        cgRealizationLocalizationIso.hom.app (cgSingular.obj X) ≫
          (Qₜ).map (cgGeometricRealizationAdjunction.counit.app X) :=
  cgGeometricRealizationAdjunction.localization_counit_app Qₛ Wₛ Qₜ Wₜ _ _ X

instance geometricHomotopyCategory_isIso_unit (X : SimplicialGeometricHomotopyCategory.{u}) :
    IsIso (geometricHomotopyCategoryAdjunction.unit.app X) := by
  let := Localization.essSurj Qₛ Wₛ
  let Y := (Qₛ).objPreimage X
  apply (NatTrans.isIso_app_iff_of_iso _ ((Qₛ).objObjPreimageIso X)).mp
  show IsIso (geometricHomotopyCategoryAdjunction.unit.app ((Qₛ).obj Y))
  rw [geometricHomotopyCategory_unit_app]
  have := Localization.inverts Qₛ Wₛ _ (cgGeometricRealization_unit_weakEquivalence Y)
  infer_instance

instance geometricHomotopyCategory_isIso_counit (X : GeometricHomotopyCategory.{u}) :
    IsIso (geometricHomotopyCategoryAdjunction.counit.app X) := by
  let := Localization.essSurj Qₜ Wₜ
  let Y := (Qₜ).objPreimage X
  apply (NatTrans.isIso_app_iff_of_iso _ ((Qₜ).objObjPreimageIso X)).mp
  show IsIso (geometricHomotopyCategoryAdjunction.counit.app ((Qₜ).obj Y))
  rw [geometricHomotopyCategory_counit_app]
  have := Localization.inverts Qₜ Wₜ _ (cgGeometricRealization_counit_weakEquivalence Y)
  infer_instance

/-- The two concrete geometric localizations are equivalent by realization and singularization. -/
@[expose]
def geometricHomotopyCategoryEquivalence :
    SimplicialGeometricHomotopyCategory.{u} ≌ GeometricHomotopyCategory.{u} :=
  geometricHomotopyCategoryAdjunction.toEquivalence

instance : cgRealizationOnHomotopyCategory.{u}.IsEquivalence :=
  geometricHomotopyCategoryEquivalence.isEquivalence_functor

instance : cgSingularOnHomotopyCategory.{u}.IsEquivalence :=
  geometricHomotopyCategoryEquivalence.isEquivalence_inverse

/-- The localized map of a simplicial morphism is invertible exactly when its
actual realized morphism is invertible after CG localization. -/
theorem isIso_localizedMap_iff_realization {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso ((Qₛ).map f) ↔ IsIso ((Qₜ).map (cgGeometricRealization.map f)) :=
  (isIso_iff_of_reflects_iso ((Qₛ).map f) cgRealizationOnHomotopyCategory).symm.trans
    (NatIso.isIso_map_iff cgRealizationLocalizationIso f)

/-- The localized map of a CG morphism is invertible exactly when its actual
singular morphism is invertible after simplicial localization. -/
theorem isIso_localizedMap_iff_singular {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y) :
    IsIso ((Qₜ).map f) ↔ IsIso ((Qₛ).map (cgSingular.map f)) :=
  (isIso_iff_of_reflects_iso ((Qₜ).map f) cgSingularOnHomotopyCategory).symm.trans
    (NatIso.isIso_map_iff cgSingularLocalizationIso f)

end

end HigherToposTheory
