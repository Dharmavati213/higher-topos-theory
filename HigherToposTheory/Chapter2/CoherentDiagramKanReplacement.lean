module

public import HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
public import HigherToposTheory.Chapter1.CGGeometricRealization
import HigherToposTheory.Chapter1.SingularWeakEquivalences

/-!
# Pointwise Kan replacement of a simplicial presheaf

The actual compactly generated realization–singular unit supplies the
pointwise weak equivalence used in the proof of
[HTT Proposition 2.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=105).
The replacement diagram acts on the original simplicial Homs using the
Cartesian product comparison and the unit on those Homs.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd toUnit)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The compactly generated realization–singular composite on simplicial sets. -/
@[expose] def kanReplacementFunctor : SSet.{u} ⥤ SSet.{u} := cgGeometricRealization ⋙ cgSingular

local instance : kanReplacementFunctor.{u}.Monoidal :=
  inferInstanceAs ((cgGeometricRealization.{u} ⋙ cgSingular.{u}).Monoidal)

private abbrev η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor.{u} := cgGeometricRealizationAdjunction.unit

private def strength (H X : SSet.{u}) :
    H ⊗ kanReplacementFunctor.obj X ⟶ kanReplacementFunctor.obj (H ⊗ X) :=
  η.app H ▷ kanReplacementFunctor.obj X ≫ Functor.LaxMonoidal.μ kanReplacementFunctor H X

@[reassoc (attr := simp)]
private theorem strength_fst (H X : SSet.{u}) :
    strength H X ≫ kanReplacementFunctor.map (fst H X) = fst H (kanReplacementFunctor.obj X) ≫ η.app H := by
  simp only [strength, Category.assoc, Functor.Monoidal.μ_fst,
    CartesianMonoidalCategory.whiskerRight_fst, Functor.id_obj]

@[reassoc (attr := simp)]
private theorem strength_snd (H X : SSet.{u}) :
    strength H X ≫ kanReplacementFunctor.map (snd H X) = snd H (kanReplacementFunctor.obj X) := by
  simp only [strength, Category.assoc, Functor.Monoidal.μ_snd,
    CartesianMonoidalCategory.whiskerRight_snd, Functor.id_obj]

private theorem product_hom_ext {Z H X : SSet.{u}}
    {f g : Z ⟶ kanReplacementFunctor.obj (H ⊗ X)}
    (h₁ : f ≫ kanReplacementFunctor.map (fst H X) = g ≫ kanReplacementFunctor.map (fst H X))
    (h₂ : f ≫ kanReplacementFunctor.map (snd H X) = g ≫ kanReplacementFunctor.map (snd H X)) : f = g := by
  apply (cancel_mono (Functor.Monoidal.μIso kanReplacementFunctor H X).inv).1
  change f ≫ Functor.OplaxMonoidal.δ kanReplacementFunctor H X =
    g ≫ Functor.OplaxMonoidal.δ kanReplacementFunctor H X
  exact CartesianMonoidalCategory.hom_ext _ _
    (by simpa only [Category.assoc, Functor.OplaxMonoidal.δ_fst] using h₁)
    (by simpa only [Category.assoc, Functor.OplaxMonoidal.δ_snd] using h₂)

@[reassoc]
private theorem strength_naturality {H K X Y : SSet.{u}} (f : H ⟶ K) (g : X ⟶ Y) :
    (f ⊗ₘ kanReplacementFunctor.map g) ≫ strength K Y =
      strength H X ≫ kanReplacementFunctor.map (f ⊗ₘ g) := by
  apply product_hom_ext
  · simp only [Category.assoc, strength_fst, CartesianMonoidalCategory.tensorHom_fst_assoc]
    rw [← kanReplacementFunctor.map_comp, CartesianMonoidalCategory.tensorHom_fst,
      kanReplacementFunctor.map_comp, strength_fst_assoc]
    rw [← η.naturality f]
    rfl
  · simp only [Category.assoc, strength_snd, CartesianMonoidalCategory.tensorHom_snd]
    rw [← kanReplacementFunctor.map_comp, CartesianMonoidalCategory.tensorHom_snd,
      kanReplacementFunctor.map_comp, strength_snd_assoc]

@[reassoc]
private theorem strength_unit (X : SSet.{u}) :
    (λ_ (kanReplacementFunctor.obj X)).inv ≫ strength (𝟙_ SSet.{u}) X = kanReplacementFunctor.map (λ_ X).inv := by
  apply product_hom_ext
  · simp only [Category.assoc, strength_fst, CartesianMonoidalCategory.leftUnitor_inv_fst_assoc]
    rw [← kanReplacementFunctor.map_comp, CartesianMonoidalCategory.leftUnitor_inv_fst,
      ← Functor.Monoidal.toUnit_ε]
    have h : η.app (𝟙_ SSet.{u}) = Functor.LaxMonoidal.ε kanReplacementFunctor := by
      simpa only [Functor.LaxMonoidal.id_ε, Category.id_comp] using NatTrans.IsMonoidal.unit (τ := η)
    rw [h]
  · simp only [Category.assoc, strength_snd, CartesianMonoidalCategory.leftUnitor_inv_snd]
    rw [← kanReplacementFunctor.map_comp, CartesianMonoidalCategory.leftUnitor_inv_snd,
      kanReplacementFunctor.map_id]

private theorem unit_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    η.app X ≫ kanReplacementFunctor.map f = f ≫ η.app Y := (η.naturality f).symm

@[reassoc]
private theorem strength_associativity (H K X : SSet.{u}) :
    H ◁ strength K X ≫ strength H (K ⊗ X) ≫ kanReplacementFunctor.map (α_ H K X).inv =
      (α_ H K (kanReplacementFunctor.obj X)).inv ≫ strength (H ⊗ K) X := by
  apply product_hom_ext
  · apply product_hom_ext
    · simp only [Category.assoc, ← kanReplacementFunctor.map_comp,
        CartesianMonoidalCategory.associator_inv_fst_fst]
      simp only [kanReplacementFunctor.map_comp, strength_fst_assoc, strength_fst,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc, unit_naturality,
        CartesianMonoidalCategory.associator_inv_fst_fst_assoc]
    · simp only [Category.assoc, ← kanReplacementFunctor.map_comp,
        CartesianMonoidalCategory.associator_inv_fst_snd]
      simp only [kanReplacementFunctor.map_comp, strength_snd_assoc, strength_fst_assoc, strength_fst,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, unit_naturality,
        CartesianMonoidalCategory.associator_inv_fst_snd_assoc]
  · simp only [Category.assoc, ← kanReplacementFunctor.map_comp, CartesianMonoidalCategory.associator_inv_snd]
    simp only [kanReplacementFunctor.map_comp, strength_snd_assoc,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc, strength_snd,
      CartesianMonoidalCategory.associator_inv_snd]

namespace SimplicialPresheaf

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {B : SmallSimplicialCategory.{u}}

private theorem evaluation_curry_app {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y)
    {d : SimplexCategoryᵒᵖ} (a : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app Y).app d ⟨a, (MonoidalClosed.curry f).app d k⟩ = f.app d ⟨a, k⟩ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y f) d) ⟨a, k⟩

/-- Unital and associative simplicial actions on the original Homs define an enriched presheaf. -/
@[expose] def ofAction (V : B → SSet.{u})
    (a : ∀ x y : B, (x ⟶[SSet.{u}] y) ⊗ V y ⟶ V x)
    (hid : ∀ x, (λ_ (V x)).inv ≫ eId SSet.{u} x ▷ V x ≫ a x x = 𝟙 _)
    (hcomp : ∀ x y z : B, (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (V z)).inv ≫
      eComp SSet.{u} x y z ▷ V z ≫ a x z = (x ⟶[SSet.{u}] y) ◁ a y z ≫ a x y) :
    SimplicialPresheaf B where
  obj x := V x.unop
  map x y := MonoidalClosed.curry ((β_ _ _).hom ≫ a y.unop x.unop)
  map_id x := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, ⟨⟩⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hid x.unop) d) v
  map_comp x y z := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, g, f⟩
    let a₁ : V x.unop ⊗ (x ⟶[SSet.{u}] y) ⟶ V y.unop := (β_ _ _).hom ≫ a y.unop x.unop
    let a₂ : V y.unop ⊗ (y ⟶[SSet.{u}] z) ⟶ V z.unop := (β_ _ _).hom ≫ a z.unop y.unop
    simp only [MonoidalClosed.compTranspose]
    change _ = ((ihom.ev (V y.unop)).app (V z.unop)).app d
      ⟨((ihom.ev (V x.unop)).app (V y.unop)).app d ⟨v, (MonoidalClosed.curry a₁).app d g⟩,
        (MonoidalClosed.curry a₂).app d f⟩
    rw [evaluation_curry_app, evaluation_curry_app]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hcomp z.unop y.unop x.unop) d) ⟨f, g, v⟩

/-- The presheaf constructed from an action has that same simplicial action. -/
@[simp] theorem ofAction_action (V : B → SSet.{u})
    (a : ∀ x y : B, (x ⟶[SSet.{u}] y) ⊗ V y ⟶ V x) (hid hcomp) (x y : B) :
    (ofAction V a hid hcomp).action x y = a x y := by
  change (β_ _ _).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ _ _).hom ≫ a x y)) = _
  rw [MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- Apply the realization–singular composite to the action after the unit and product comparison. -/
def pointwiseKanReplacementAction (F : SimplicialPresheaf B) (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ kanReplacementFunctor.obj (F.value y) ⟶ kanReplacementFunctor.obj (F.value x) :=
  strength (x ⟶[SSet.{u}] y) (F.value y) ≫ kanReplacementFunctor.map (F.action x y)

private theorem replacementAction_id (F : SimplicialPresheaf B) (x : B) :
    (λ_ (kanReplacementFunctor.obj (F.value x))).inv ≫
        eId SSet.{u} x ▷ kanReplacementFunctor.obj (F.value x) ≫ F.pointwiseKanReplacementAction x x =
      𝟙 _ := by
  rw [pointwiseKanReplacementAction, ← tensorHom_id, ← kanReplacementFunctor.map_id,
    strength_naturality_assoc, strength_unit_assoc, kanReplacementFunctor.map_id, tensorHom_id,
    ← kanReplacementFunctor.map_comp, ← kanReplacementFunctor.map_comp, F.action_id,
    kanReplacementFunctor.map_id]

private theorem replacementAction_comp (F : SimplicialPresheaf B) (x y z : B) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (kanReplacementFunctor.obj (F.value z))).inv ≫
      eComp SSet.{u} x y z ▷ kanReplacementFunctor.obj (F.value z) ≫
        F.pointwiseKanReplacementAction x z =
      (x ⟶[SSet.{u}] y) ◁ F.pointwiseKanReplacementAction y z ≫ F.pointwiseKanReplacementAction x y := by
  dsimp only [pointwiseKanReplacementAction]
  rw [← tensorHom_id, ← kanReplacementFunctor.map_id, strength_naturality_assoc, tensorHom_id,
    ← strength_associativity_assoc, ← kanReplacementFunctor.map_comp, ← kanReplacementFunctor.map_comp,
    F.action_comp, kanReplacementFunctor.map_comp,
    whiskerLeft_comp_assoc, ← id_tensorHom (x ⟶[SSet.{u}] y) (F.action y z),
    ← strength_naturality_assoc, id_tensorHom]

/-- Replace a simplicial presheaf by applying the actual compactly generated
realization–singular composite to its values and extending its simplicial action. -/
@[expose] def pointwiseKanReplacement (F : SimplicialPresheaf B) : SimplicialPresheaf B :=
  ofAction (fun x ↦ kanReplacementFunctor.obj (F.value x)) F.pointwiseKanReplacementAction
    (by exact replacementAction_id F) (by exact replacementAction_comp F)

/-- At the original label, the replacement is the actual singular complex of the realization. -/
theorem pointwiseKanReplacement_value (F : SimplicialPresheaf B) (x : B) :
    F.pointwiseKanReplacement.value x = cgSingular.obj (cgGeometricRealization.obj (F.value x)) := rfl

/-- The replacement preserves the original action through the CG product comparison. -/
theorem pointwiseKanReplacement_action (F : SimplicialPresheaf B) (x y : B) :
    F.pointwiseKanReplacement.action x y =
      cgGeometricRealizationAdjunction.unit.app (x ⟶[SSet.{u}] y) ▷
          kanReplacementFunctor.obj (F.value y) ≫
        Functor.LaxMonoidal.μ (cgGeometricRealization ⋙ cgSingular) (x ⟶[SSet.{u}] y) (F.value y) ≫
        kanReplacementFunctor.map (F.action x y) := by
  have h : F.pointwiseKanReplacement.action x y = F.pointwiseKanReplacementAction x y :=
    ofAction_action _ _ _ _ x y
  simp only [pointwiseKanReplacementAction, strength, Category.assoc] at h
  exact h

private theorem replacement_naturality (F : SimplicialPresheaf B) (x y : B) :
    F.action x y ≫ η.app (F.value x) =
      (x ⟶[SSet.{u}] y) ◁ η.app (F.value y) ≫ F.pointwiseKanReplacement.action x y := by
  have h := NatTrans.IsMonoidal.tensor (τ := η) (x ⟶[SSet.{u}] y) (F.value y)
  change 𝟙 _ ≫ η.app ((x ⟶[SSet.{u}] y) ⊗ F.value y) = _ at h
  rw [Category.id_comp] at h
  rw [← unit_naturality (F.action x y), h, tensorHom_def']
  simp only [pointwiseKanReplacement_action, Category.assoc, Functor.id_obj]
  rfl

/-- The unit of the compactly generated adjunction acts as a genuine enriched transformation. -/
def pointwiseKanReplacementUnit (F : SimplicialPresheaf B) :
    F.Transformation F.pointwiseKanReplacement :=
  Transformation.ofAction (fun x ↦ η.app (F.value x)) F.replacement_naturality

/-- The unit transformation has the original compactly generated adjunction unit components. -/
@[simp] theorem pointwiseKanReplacementUnit_mapValue (F : SimplicialPresheaf B) (x : B) :
    Transformation.mapValue F.pointwiseKanReplacementUnit x =
      cgGeometricRealizationAdjunction.unit.app (F.value x) :=
  Transformation.mapValue_ofAction _ _ _

/-- The actual replacement is Kan at every original object. -/
theorem pointwiseKanReplacement_kanComplex (F : SimplicialPresheaf B) (x : B) :
    (F.pointwiseKanReplacement.value x).KanComplex := by
  rw [pointwiseKanReplacement_value]
  let X := cgGeometricRealization.obj (F.value x)
  let e := cgSingularIso.app X
  have hFibration : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom hFibration
    (singularSet_kanComplex (cgForgetToTop.obj X))

/-- The actual enriched unit transformation is a geometric weak equivalence at every object. -/
theorem pointwiseKanReplacementUnit_weakEquivalence (F : SimplicialPresheaf B) (x : B) :
    simplicialGeometricWeakEquivalences (Transformation.mapValue F.pointwiseKanReplacementUnit x) := by
  rw [pointwiseKanReplacementUnit_mapValue]
  exact cgGeometricRealization_unit_weakEquivalence (F.value x)

end SimplicialPresheaf

namespace SimplicialPresheafDiagram

variable {B : SmallSimplicialCategory.{u}}

/-- The pointwise Kan replacement in the actual enriched diagram category. -/
@[expose] def kanReplacement (F : SimplicialPresheafDiagram B) : SimplicialPresheafDiagram B :=
  ⟨F.presheaf.pointwiseKanReplacement⟩

/-- The enriched unit morphism in the actual diagram category. -/
def kanReplacementUnit (F : SimplicialPresheafDiagram B) : F ⟶ F.kanReplacement :=
  F.presheaf.pointwiseKanReplacementUnit

/-- The canonical replacement of an actual diagram is pointwise Kan. -/
theorem kanReplacement_value_kanComplex (F : SimplicialPresheafDiagram B) (b : B) :
    (F.kanReplacement.presheaf.value b).KanComplex :=
  F.presheaf.pointwiseKanReplacement_kanComplex b

/-- Every component of the enriched replacement morphism is the original CG unit. -/
@[simp] theorem kanReplacementUnit_component (F : SimplicialPresheafDiagram B) (b : B) :
    component F.kanReplacementUnit b = cgGeometricRealizationAdjunction.unit.app (F.presheaf.value b) :=
  F.presheaf.pointwiseKanReplacementUnit_mapValue b

/-- The enriched replacement morphism is a pointwise geometric weak equivalence. -/
theorem kanReplacementUnit_component_weakEquivalence (F : SimplicialPresheafDiagram B) (b : B) :
    simplicialGeometricWeakEquivalences (component F.kanReplacementUnit b) :=
  F.presheaf.pointwiseKanReplacementUnit_weakEquivalence b

end SimplicialPresheafDiagram

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

/-- The actual straightening diagram admits the pointwise Kan replacement used in the proof
of HTT Proposition 2.2.3.15. The original right adjoint sends that replacement to a right fibration. -/
theorem coherentStraightening_hasPointwiseKanReplacement
    (φ : coherentRealization.obj S ⟶ B) (P : Over S) :
    ∃ (F : SimplicialPresheafDiagram B) (a : (coherentStraighteningFunctor φ).obj P ⟶ F),
      (∀ b : B, (F.presheaf.value b).KanComplex) ∧
      (∀ b : B, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component a b)) ∧
      IsRightFibration ((coherentUnstraighteningFunctor φ).obj F).hom := by
  let F := (coherentStraighteningFunctor φ).obj P
  have hKan : ∀ b : B, (F.kanReplacement.presheaf.value b).KanComplex := F.kanReplacement_value_kanComplex
  exact ⟨F.kanReplacement, F.kanReplacementUnit, hKan, F.kanReplacementUnit_component_weakEquivalence,
    coherentUnstraighteningFunctor_isRightFibration φ F.kanReplacement⟩

end

end HigherToposTheory
