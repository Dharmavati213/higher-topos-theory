module

public import HigherToposTheory.Chapter2.CoherentUnstraighteningProducts

/-!
# The simplicially enriched unstraightening functor

The mapping simplicial sets of diagrams and slice objects use the original
parameterized maps. Their composition uses the same parameter in both maps.
The unit-shaped morphisms recover the ordinary diagram and slice morphisms.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {B : SmallSimplicialCategory.{u}} {S : SSet.{u}}

/-- The simplicial enrichment of enriched presheaf diagrams. -/
@[expose, instance_reducible] def SimplicialPresheafDiagram.simplicialEnrichment (B : SmallSimplicialCategory.{u}) :
    EnrichedCategory SSet.{u} (SimplicialPresheafDiagram B) where
  Hom F G := SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf
  id F :=
    { app _ := ↾(fun _ ↦ SimplicialPresheaf.ParameterizedTransformation.id F.presheaf _)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro _
        apply SimplicialPresheaf.ParameterizedTransformation.ext
        funext _
        rfl }
  comp _ _ _ :=
    { app _ := ↾(fun ⟨a, b⟩ ↦ a.comp b)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, b⟩
        apply SimplicialPresheaf.ParameterizedTransformation.ext
        funext _
        rfl }
  id_comp _ _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    intro _
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext _
    rfl
  comp_id _ _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    intro _
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext _
    rfl
  assoc _ _ _ _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    intro _
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext _
    rfl

/-- The simplicial enrichment of the slice over the original base. -/
@[expose, instance_reducible] def sliceSimplicialEnrichment (S : SSet.{u}) : EnrichedCategory SSet.{u} (Over S) where
  Hom A B := sliceEnrichedMapping A B
  id A :=
    { app _ := ↾(fun _ ↦ SliceParameterizedMap.id A _)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro _
        apply Subtype.ext
        rfl }
  comp _ _ _ :=
    { app _ := ↾(fun ⟨a, b⟩ ↦ SliceParameterizedMap.comp a b)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, b⟩
        apply Subtype.ext
        rfl }
  id_comp _ _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    intro _
    apply Subtype.ext
    rfl
  comp_id _ _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    intro _
    apply Subtype.ext
    rfl
  assoc _ _ _ _ := by
    apply SSet.hom_ext
    intro _
    apply ConcreteCategory.hom_ext
    intro _
    apply Subtype.ext
    rfl

scoped[SimplicialUnstraightening] attribute [instance]
  HigherToposTheory.SimplicialPresheafDiagram.simplicialEnrichment
  HigherToposTheory.sliceSimplicialEnrichment

open scoped SimplicialUnstraightening

/-- The actual simplicial functor of HTT Remark 2.2.2.12. The functor
records both enrichment choices in its type. Open the
`SimplicialUnstraightening` scope to use them with enriched-category notation. -/
@[expose] def coherentUnstraighteningEnrichedFunctor (φ : coherentRealization.obj S ⟶ B) :
    EnrichedFunctor SSet.{u} (SimplicialPresheafDiagram B) (Over S) where
  obj := (coherentUnstraighteningFunctor φ).obj
  map F G := coherentUnstraighteningEnrichedHom F.presheaf φ (G₀ := G.presheaf)
  map_id F := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    apply Subtype.ext
    change ((coherentUnstraighteningEnrichedHom F.presheaf φ).app d
      (SimplicialPresheaf.ParameterizedTransformation.id F.presheaf (stdSimplex.obj d.unop))).val =
        fst _ _
    rw [coherentUnstraighteningEnrichedHom_app_val]
    exact coherentUnstraighteningParameterizedMap_id F.presheaf φ _
  map_comp F G H := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    apply Subtype.ext
    change ((coherentUnstraighteningEnrichedHom F.presheaf φ (G₀ := H.presheaf)).app d (a.comp b)).val =
      lift (((coherentUnstraighteningEnrichedHom F.presheaf φ (G₀ := G.presheaf)).app d a).val) (snd _ _) ≫
        ((coherentUnstraighteningEnrichedHom G.presheaf φ (G₀ := H.presheaf)).app d b).val
    have ha := coherentUnstraighteningEnrichedHom_app_val F.presheaf φ d a
    have hb := coherentUnstraighteningEnrichedHom_app_val G.presheaf φ d b
    have hab := coherentUnstraighteningEnrichedHom_app_val F.presheaf φ d (a.comp b)
    exact hab.trans ((coherentUnstraighteningParameterizedMap_comp F.presheaf φ a b).trans
      (congrArg₂ (fun f g ↦ lift f (snd _ _) ≫ g) ha.symm hb.symm))

private def pointSection (X : SSet.{u}) : X ⟶ X ⊗ (Δ[0] : SSet.{u}) :=
  lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)

private theorem pointSection_fst (X : SSet.{u}) : pointSection X ≫ fst _ _ = 𝟙 X :=
  lift_fst _ _

private theorem fst_pointSection (X : SSet.{u}) : fst X (Δ[0] : SSet.{u}) ≫ pointSection X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, pointSection_fst, Category.comp_id, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem pointSimplex_eq (d : SimplexCategoryᵒᵖ) (x y : (Δ[0] : SSet.{u}).obj d) : x = y := by
  apply stdSimplex.objEquiv.injective
  exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The zero-simplices of the simplicial mapping object are the original
enriched natural transformations of diagrams. -/
def SimplicialPresheafDiagram.zeroHomEquiv (F G : SimplicialPresheafDiagram B) :
    (F ⟶ G) ≃ (SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf) _⦋0⦌ where
  toFun := SimplicialPresheaf.ParameterizedTransformation.ofTransformation F.presheaf Δ[0]
  invFun a :=
    SimplicialPresheaf.Transformation.ofAction (P := F.presheaf) (Q := G.presheaf)
      (fun x ↦ pointSection (F.presheaf.value x) ≫ a.app x) (fun x y ↦ by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨h, v⟩
        let kx := (stdSimplex.isTerminalObj₀.from (F.presheaf.value x)).app d
          ((F.presheaf.action x y).app d ⟨h, v⟩)
        let ky := (stdSimplex.isTerminalObj₀.from (F.presheaf.value y)).app d v
        change (a.app x).app d ⟨(F.presheaf.action x y).app d ⟨h, v⟩, kx⟩ =
          (G.presheaf.action x y).app d ⟨h, (a.app y).app d ⟨v, ky⟩⟩
        rw [pointSimplex_eq d kx ky]
        exact a.naturality_app x y d h v ky)
  left_inv f := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component, SimplicialPresheaf.Transformation.mapValue_ofAction]
    change pointSection (F.presheaf.value x) ≫ fst _ _ ≫ SimplicialPresheafDiagram.component f x = _
    rw [← Category.assoc, pointSection_fst, Category.id_comp]
  right_inv a := by
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext x
    change fst _ _ ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction _ _) x = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, ← Category.assoc,
      fst_pointSection, Category.id_comp]

/-- The zero-simplices of the slice mapping object are original slice maps. -/
def sliceZeroHomEquiv (A B : Over S) : (A ⟶ B) ≃ (sliceEnrichedMapping A B) _⦋0⦌ where
  toFun f := ⟨fst _ _ ≫ f.left, by rw [Category.assoc, Over.w f]⟩
  invFun f := Over.homMk (pointSection A.left ≫ f.val) (by
    rw [Category.assoc, f.property, ← Category.assoc, pointSection_fst, Category.id_comp])
  left_inv f := by
    apply Over.OverMorphism.ext
    change pointSection _ ≫ fst _ _ ≫ f.left = _
    rw [← Category.assoc, pointSection_fst, Category.id_comp]
  right_inv f := by
    apply Subtype.ext
    change fst _ _ ≫ pointSection _ ≫ f.val = _
    rw [← Category.assoc, fst_pointSection, Category.id_comp]

private def globalSimplexEquiv (X : SSet.{u}) : ((𝟙_ SSet.{u}) ⟶ X) ≃ X _⦋0⦌ :=
  ((stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u}))).symm.homCongr (Iso.refl X)).trans
      SSet.yonedaEquiv

private theorem globalSimplexEquiv_comp {X Y : SSet.{u}} (f : (𝟙_ SSet.{u}) ⟶ X) (g : X ⟶ Y) :
    globalSimplexEquiv Y (f ≫ g) = g.app (op ⦋0⦌) (globalSimplexEquiv X f) := by
  simp only [globalSimplexEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

/-- Ordinary diagram morphisms identify with unit-shaped enriched morphisms. -/
def SimplicialPresheafDiagram.enrichedUnitHomEquiv (F G : SimplicialPresheafDiagram B) :
    (F ⟶ G) ≃ ((𝟙_ SSet.{u}) ⟶ (F ⟶[SSet.{u}] G)) :=
  (SimplicialPresheafDiagram.zeroHomEquiv F G).trans (globalSimplexEquiv _).symm

/-- Ordinary slice morphisms identify with unit-shaped enriched morphisms. -/
def sliceEnrichedUnitHomEquiv (A B : Over S) : (A ⟶ B) ≃ ((𝟙_ SSet.{u}) ⟶ (A ⟶[SSet.{u}] B)) :=
  (sliceZeroHomEquiv A B).trans (globalSimplexEquiv _).symm

/-- On unit-shaped morphisms the enriched functor agrees with the original
ordinary unstraightening functor under the canonical identifications. -/
theorem coherentUnstraighteningEnrichedFunctor_unitHom (φ : coherentRealization.obj S ⟶ B)
    {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) :
    SimplicialPresheafDiagram.enrichedUnitHomEquiv F G a ≫
      (coherentUnstraighteningEnrichedFunctor φ).map F G =
    sliceEnrichedUnitHomEquiv _ _ ((coherentUnstraighteningFunctor φ).map a) := by
  let X := SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf
  let Y := sliceEnrichedMapping (F.presheaf.unstraightening φ) (G.presheaf.unstraightening φ)
  let h : X ⟶ Y := coherentUnstraighteningEnrichedHom F.presheaf φ
  change (globalSimplexEquiv X).symm (SimplicialPresheafDiagram.zeroHomEquiv F G a) ≫ h =
    (globalSimplexEquiv Y).symm (sliceZeroHomEquiv _ _ ((coherentUnstraighteningFunctor φ).map a))
  apply (globalSimplexEquiv Y).injective
  rw [globalSimplexEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Subtype.ext
  exact (coherentUnstraighteningEnrichedHom_app_val F.presheaf φ (op ⦋0⦌) _).trans
    (coherentUnstraighteningParameterizedMap_ofTransformation F.presheaf φ Δ[0] a)

end

end HigherToposTheory
