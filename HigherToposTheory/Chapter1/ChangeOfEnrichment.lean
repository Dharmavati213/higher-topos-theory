module

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Change of enrichment

[HTT Remark A.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=815)
transports hom objects, composition and units along a lax monoidal functor.
Lurie places the later hom first in the tensor product. We use Mathlib's
monoidal opposite, which keeps the arrows and reverses tensor factors, to
express that convention. The underlying ordinary category takes points of
the enriched homs using Mathlib's lax monoidal tensor-unit coyoneda.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor.LaxMonoidal MonoidalCategory MonoidalOpposite Opposite

universe v w u u' d

namespace HigherToposTheory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
variable {W : Type u'} [Category.{w} W] [MonoidalCategory W]

/-- A functor between monoidal opposites keeps its action on objects and arrows. -/
def monoidalOppositeFunctor (F : V ⥤ W) : Vᴹᵒᵖ ⥤ Wᴹᵒᵖ :=
  unmopFunctor _ ⋙ F ⋙ mopFunctor _

instance (F : V ⥤ W) [F.LaxMonoidal] : (monoidalOppositeFunctor F).LaxMonoidal where
  ε := (ε F).mop
  μ X Y := (μ F Y.unmop X.unmop).mop
  μ_natural_left f Z := MonoidalOpposite.hom_ext (μ_natural_right F Z.unmop f.unmop)
  μ_natural_right Z f := MonoidalOpposite.hom_ext (μ_natural_left F f.unmop Z.unmop)
  associativity X Y Z := MonoidalOpposite.hom_ext
    (associativity_inv F Z.unmop Y.unmop X.unmop)
  left_unitality X := MonoidalOpposite.hom_ext (right_unitality F X.unmop)
  right_unitality X := MonoidalOpposite.hom_ext (left_unitality F X.unmop)

/-- Change enrichment along `F` on the original object type `D`, using Lurie's
order of tensor factors in both enrichments. -/
abbrev changeEnrichment (F : V ⥤ W) [F.LaxMonoidal] (D : Type d) :=
  TransportEnrichment (monoidalOppositeFunctor F) D

section Transport

variable (F : V ⥤ W) [F.LaxMonoidal] {D : Type d} [EnrichedCategory Vᴹᵒᵖ D]

/-- The transported mapping object is the image of the original mapping object. -/
theorem changeEnrichment_hom (X Y : D) :
    (EnrichedCategory.Hom (V := Wᴹᵒᵖ) (C := changeEnrichment F D) X Y).unmop =
      F.obj (X ⟶[Vᴹᵒᵖ] Y).unmop :=
  rfl

/-- The transported unit is the lax unit followed by the image of the enriched unit. -/
theorem changeEnrichment_id (X : D) :
    (eId (C := changeEnrichment F D) Wᴹᵒᵖ X).unmop =
      ε F ≫ F.map (eId Vᴹᵒᵖ X).unmop :=
  rfl

/-- The transported composition uses the lax tensorator in the order displayed in HTT. -/
theorem changeEnrichment_comp (X Y Z : D) :
    (eComp (C := changeEnrichment F D) Wᴹᵒᵖ X Y Z).unmop =
      μ F (Y ⟶[Vᴹᵒᵖ] Z).unmop (X ⟶[Vᴹᵒᵖ] Y).unmop ≫ F.map (eComp Vᴹᵒᵖ X Y Z).unmop :=
  rfl

end Transport

/-- The lax unit for maps out of the tensor unit picks out its identity. -/
theorem tensorUnitCoyoneda_unit (V : Type u) [Category.{v} V] [MonoidalCategory V] :
    ε (coyoneda.obj (op (𝟙_ V))) PUnit.unit = 𝟙 (𝟙_ V) :=
  rfl

/-- The tensorator for maps out of the tensor unit forms the tensor of two points. -/
theorem tensorUnitCoyoneda_tensor {A B : V} (a : 𝟙_ V ⟶ A) (b : 𝟙_ V ⟶ B) :
    μ (coyoneda.obj (op (𝟙_ V))) A B (a, b) = (λ_ (𝟙_ V)).inv ≫ (a ⊗ₘ b) :=
  rfl

section Underlying

variable (V) {D : Type d} [EnrichedCategory Vᴹᵒᵖ D]

/-- Ordinary morphisms in the underlying category are maps from the tensor unit
to the original enriched hom object. -/
def changeEnrichmentUnderlyingHomEquiv (X Y : D) :
    (ForgetEnrichment.of Vᴹᵒᵖ X ⟶ ForgetEnrichment.of Vᴹᵒᵖ Y) ≃
      (𝟙_ V ⟶ (X ⟶[Vᴹᵒᵖ] Y).unmop) where
  toFun f := (ForgetEnrichment.homTo Vᴹᵒᵖ f).unmop
  invFun f := ForgetEnrichment.homOf Vᴹᵒᵖ f.mop
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem changeEnrichmentUnderlyingHomEquiv_id (X : D) :
    changeEnrichmentUnderlyingHomEquiv V X X (𝟙 _) = (eId Vᴹᵒᵖ X).unmop := by
  change (ForgetEnrichment.homTo Vᴹᵒᵖ (𝟙 (ForgetEnrichment.of Vᴹᵒᵖ X))).unmop = _
  rw [ForgetEnrichment.homTo_id]
  rfl

theorem changeEnrichmentUnderlyingHomEquiv_comp {X Y Z : D}
    (f : ForgetEnrichment.of Vᴹᵒᵖ X ⟶ ForgetEnrichment.of Vᴹᵒᵖ Y)
    (g : ForgetEnrichment.of Vᴹᵒᵖ Y ⟶ ForgetEnrichment.of Vᴹᵒᵖ Z) :
    changeEnrichmentUnderlyingHomEquiv V X Z (f ≫ g) =
      (λ_ (𝟙_ V)).inv ≫
        (changeEnrichmentUnderlyingHomEquiv V Y Z g ⊗ₘ
          changeEnrichmentUnderlyingHomEquiv V X Y f) ≫
        (eComp Vᴹᵒᵖ X Y Z).unmop := by
  change (ForgetEnrichment.homTo Vᴹᵒᵖ (f ≫ g)).unmop = _
  rw [ForgetEnrichment.homTo_comp, unmop_comp, unmop_comp, unmop_inv_leftUnitor,
    unmop_tensorHom, Category.assoc, unitors_inv_equal]
  rfl

local notation "PointEnrichment" => changeEnrichment (coyoneda.obj (op (𝟙_ V))) D

/-- Taking the transported unit at the unique point of the Cartesian unit
gives the identity of the underlying category. -/
theorem changeEnrichmentUnderlyingHomEquiv_id_eq_transport (X : D) :
    (eId (C := PointEnrichment) (Type v)ᴹᵒᵖ X).unmop PUnit.unit =
      changeEnrichmentUnderlyingHomEquiv V X X (𝟙 _) := by
  rw [changeEnrichment_id, changeEnrichmentUnderlyingHomEquiv_id]
  change ε (coyoneda.obj (op (𝟙_ V))) PUnit.unit ≫ (eId Vᴹᵒᵖ X).unmop = _
  rw [tensorUnitCoyoneda_unit, Category.id_comp]

/-- Evaluating the transported composition on the ordered pair of points
gives composition in the underlying category. -/
theorem changeEnrichmentUnderlyingHomEquiv_comp_eq_transport {X Y Z : D}
    (f : ForgetEnrichment.of Vᴹᵒᵖ X ⟶ ForgetEnrichment.of Vᴹᵒᵖ Y)
    (g : ForgetEnrichment.of Vᴹᵒᵖ Y ⟶ ForgetEnrichment.of Vᴹᵒᵖ Z) :
    (eComp (C := PointEnrichment) (Type v)ᴹᵒᵖ X Y Z).unmop
      (changeEnrichmentUnderlyingHomEquiv V Y Z g, changeEnrichmentUnderlyingHomEquiv V X Y f) =
        changeEnrichmentUnderlyingHomEquiv V X Z (f ≫ g) := by
  rw [changeEnrichment_comp, changeEnrichmentUnderlyingHomEquiv_comp]
  change μ (coyoneda.obj (op (𝟙_ V))) _ _ (_, _) ≫ (eComp Vᴹᵒᵖ X Y Z).unmop = _
  rw [tensorUnitCoyoneda_tensor, Category.assoc]

end Underlying

end HigherToposTheory
