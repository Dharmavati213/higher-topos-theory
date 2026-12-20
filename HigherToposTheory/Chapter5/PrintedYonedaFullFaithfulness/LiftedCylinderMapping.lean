module

import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter4.PointedYonedaTriangles
import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}

private def cylinderPrismEquiv {T S : SSet.{u}} (x y : S _⦋0⦌) :
    (T ⟶ cylinderMappingFiber x y) ≃
      {f : T ⊗ (Δ[1] : SSet.{u}) ⟶ S // SSet.ι₀ ≫ f = SSet.const x ∧ SSet.ι₁ ≫ f = SSet.const y} :=
  (cylinderMappingFiberHomEquiv x y).trans <|
    ((Iso.homCongr (β_ T (Δ[1] : SSet.{u})).symm (Iso.refl S)).subtypeEquiv (by
      intro f
      change _ ↔ SSet.ι₀ ≫ ((β_ T (Δ[1] : SSet.{u})).hom ≫ f ≫ 𝟙 _) = _ ∧
        SSet.ι₁ ≫ ((β_ T (Δ[1] : SSet.{u})).hom ≫ f ≫ 𝟙 _) = _
      rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
        ι₀_braiding_eq_leftCylinderEndpoint, ι₁_braiding_eq_leftCylinderEndpoint]))

private theorem cylinderPrismEquiv_val {T S : SSet.{u}} (x y : S _⦋0⦌)
    (f : T ⟶ cylinderMappingFiber x y) :
    (cylinderPrismEquiv x y f).val = cylinderFamilyPrism f := by
  change (β_ T (Δ[1] : SSet.{u})).hom ≫ (cylinderMappingFiberHomEquiv _ _ f).val ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftCylinderIso_natural {T V : SSet.{u}} (f : T ⟶ V) :
    (U.map f ▷ (Δ[1] : SSet.{u+1})) ≫ (liftCylinderIso.{u,u+1} V).inv =
      (liftCylinderIso.{u,u+1} T).inv ≫ U.map (f ▷ Δ[1]) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a,b⟩
  rfl

private theorem ulift_map_const {T S : SSet.{u}} (x : S _⦋0⦌) :
    U.map (SSet.const x : T ⟶ S) = SSet.const (ULift.up x) := rfl

set_option backward.isDefEq.respectTransparency false in
private def liftedPrismEquiv {T S : SSet.{u}} (x y : S _⦋0⦌) :
    (T ⟶ cylinderMappingFiber x y) ≃
      (U.obj T ⟶ cylinderMappingFiber (X := U.obj S) (ULift.up x) (ULift.up y)) :=
  (cylinderPrismEquiv x y).trans <|
  (((fullyFaithfulSSetULift.{u,u+1}.homEquiv : (T ⊗ (Δ[1] : SSet.{u}) ⟶ S) ≃ _).trans
      (Iso.homCongr (liftCylinderIso.{u,u+1} T) (Iso.refl _))).subtypeEquiv (by
    intro f
    change _ ↔ SSet.ι₀ ≫ ((liftCylinderIso.{u,u+1} T).inv ≫ U.map f ≫ 𝟙 _) = _ ∧
      SSet.ι₁ ≫ ((liftCylinderIso.{u,u+1} T).inv ≫ U.map f ≫ 𝟙 _) = _
    constructor
    · rintro ⟨h₀,h₁⟩
      rw [Category.comp_id]
      constructor
      · rw [← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
          h₀, ulift_map_const]
      · rw [← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
          h₁, ulift_map_const]
    · rintro ⟨h₀,h₁⟩
      constructor
      · apply fullyFaithfulSSetULift.{u,u+1}.map_injective
        rw [Functor.map_comp, ulift_map_const, ← h₀, Category.comp_id, ← liftCylinderIso_ι₀,
          Category.assoc, Iso.hom_inv_id_assoc]
      · apply fullyFaithfulSSetULift.{u,u+1}.map_injective
        rw [Functor.map_comp, ulift_map_const, ← h₁, Category.comp_id, ← liftCylinderIso_ι₁,
          Category.assoc, Iso.hom_inv_id_assoc])).trans (cylinderPrismEquiv _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPrismEquiv_prism {T S : SSet.{u}} (x y : S _⦋0⦌) (f : T ⟶ cylinderMappingFiber x y) :
    cylinderFamilyPrism (liftedPrismEquiv x y f) =
      (liftCylinderIso.{u,u+1} T).inv ≫ U.map (cylinderFamilyPrism f) := by
  rw [← cylinderPrismEquiv_val, liftedPrismEquiv]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change (liftCylinderIso.{u,u+1} T).inv ≫ U.map (cylinderPrismEquiv x y f).val ≫ 𝟙 _ = _
  rw [Category.comp_id, cylinderPrismEquiv_val]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPrismEquiv_natural {T V S : SSet.{u}} (x y : S _⦋0⦌) (k : T ⟶ V)
    (f : V ⟶ cylinderMappingFiber x y) :
    liftedPrismEquiv x y (k ≫ f) = U.map k ≫ liftedPrismEquiv x y f := by
  apply (cylinderPrismEquiv (S := U.obj S) (ULift.up x) (ULift.up y)).injective
  apply Subtype.ext
  rw [cylinderPrismEquiv_val, cylinderPrismEquiv_val, liftedPrismEquiv_prism, cylinderFamilyPrism_precomp,
    cylinderFamilyPrism_precomp, liftedPrismEquiv_prism, ← Category.assoc, liftCylinderIso_natural,
    Category.assoc, ← Functor.map_comp]

private def cylinderLiftMap {S : SSet.{u}} (x y : S _⦋0⦌) :
    U.obj (cylinderMappingFiber x y) ⟶ cylinderMappingFiber (X := U.obj S) (ULift.up x) (ULift.up y) :=
  liftedPrismEquiv x y (𝟙 _)

private theorem cylinderLiftMap_probe {T S : SSet.{u}} (x y : S _⦋0⦌) (f : T ⟶ cylinderMappingFiber x y) :
    U.map f ≫ cylinderLiftMap x y = liftedPrismEquiv x y f := by
  rw [cylinderLiftMap, ← liftedPrismEquiv_natural, Category.comp_id]

private theorem cylinderLiftMap_isIso {S : SSet.{u}} (x y : S _⦋0⦌) :
    IsIso (cylinderLiftMap x y) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  rw [isIso_iff_bijective]
  let E := stdSimplexULiftIso.{u,u+1}.app d.unop
  let A := cylinderMappingFiber x y
  let B := cylinderMappingFiber (X := U.obj S) (ULift.up x) (ULift.up y)
  let e₀ : (U.obj A).obj d ≃ (stdSimplex.{u}.obj d.unop ⟶ A) :=
    Equiv.ulift.trans SSet.yonedaEquiv.symm
  let e₁ : (U.obj (stdSimplex.{u}.obj d.unop) ⟶ B) ≃ B.obj d :=
    (Iso.homCongr E (Iso.refl B)).trans SSet.yonedaEquiv
  have he : ∀ s : (U.obj A).obj d, e₁ (liftedPrismEquiv x y (e₀ s)) = (cylinderLiftMap x y).app d s := by
    intro s
    have h : yonedaEquiv (E.inv ≫ U.map (e₀ s)) = s := by
      change ((E.inv ≫ U.map (e₀ s)).app d)
        (stdSimplex.objEquiv.symm (𝟙 d.unop)) = s
      change ULift.up (yonedaEquiv (e₀ s)) = s
      exact ULift.ext (Equiv.apply_symm_apply _ _)
    rw [← cylinderLiftMap_probe]
    change yonedaEquiv (E.inv ≫ (U.map (e₀ s) ≫ cylinderLiftMap x y) ≫ 𝟙 _) = _
    rw [Category.comp_id, ← Category.assoc, yonedaEquiv_comp, h]
  exact (funext he) ▸ (e₀.trans ((liftedPrismEquiv x y).trans e₁)).bijective

/-- The strict cylinder mapping fibre commutes with universe lifting, and the
isomorphism acts on parameterized cylinders by lifting their actual prisms. -/
def cylinderMappingFiberULiftIso {S : SSet.{u}} (x y : S _⦋0⦌) :
    U.obj (cylinderMappingFiber x y) ≅ cylinderMappingFiber (X := U.obj S) (ULift.up x) (ULift.up y) :=
  @asIso _ _ _ _ (cylinderLiftMap x y) (cylinderLiftMap_isIso x y)

theorem cylinderMappingFiberULiftIso_prism {T S : SSet.{u}} (x y : S _⦋0⦌)
    (f : T ⟶ cylinderMappingFiber x y) :
    cylinderFamilyPrism (U.map f ≫ (cylinderMappingFiberULiftIso x y).hom) =
      (liftCylinderIso.{u,u+1} T).inv ≫ U.map (cylinderFamilyPrism f) := by
  exact (congrArg cylinderFamilyPrism (cylinderLiftMap_probe x y f)).trans
    (liftedPrismEquiv_prism x y f)

end
end HigherToposTheory
