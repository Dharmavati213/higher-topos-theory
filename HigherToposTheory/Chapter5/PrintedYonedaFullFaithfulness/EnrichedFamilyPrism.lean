module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedCylinderMapping
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter4.GeometricUniverseLift

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct (pair π₁ π₂)
private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev P := SimplicialCategoryProduct.obj

variable {A B : SmallSimplicialCategory.{u}} (F : EnrichedFunctor SSet.{u} (P A B) KanCat.{u})
  (a b : A)

private abbrev K := U.obj (a ⟶[SSet.{u}] b)
private abbrev S := U.obj (N.obj A)
private abbrev T := U.obj (N.obj B)

private def liftedEnrichedPrism : K a b ⊗ (Δ[1] : SSet.{u+1}) ⟶ S (A := A) :=
  (liftCylinderIso.{u,u+1} _).inv ≫ U.map (coherentHomCylinder a b)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedEnrichedPrism_zero :
    SSet.ι₀ ≫ liftedEnrichedPrism a b =
      SSet.const (ULift.up ((coherentNerveVertexEquiv A).symm a)) := by
  rw [liftedEnrichedPrism, ← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, coherentHomCylinder_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedEnrichedPrism_one :
    SSet.ι₁ ≫ liftedEnrichedPrism a b =
      SSet.const (ULift.up ((coherentNerveVertexEquiv A).symm b)) := by
  rw [liftedEnrichedPrism, ← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, coherentHomCylinder_one]
  rfl

/-- The prism of functors from the original indexing nerve whose parameter
is the original enriched Hom. -/
def enrichedFamilyPrism : K a b ⊗ (Δ[1] : SSet.{u+1}) ⟶ (ihom (T (B := B))).obj spaces.{u} :=
  curry ((β_ (T (B := B)) (K a b ⊗ Δ[1])).hom ≫ (liftedEnrichedPrism a b ▷ _) ≫ liftedProductNerveLabel F)

private abbrev labelAtObject (c : A) :=
  (pair (constantLabel B A c) (𝟙 B)).comp SSet.{u} F

set_option backward.isDefEq.respectTransparency false in
private theorem enrichedFamilyPrism_endpoint (i : Fin 2) (c : A)
    (he : (lift (𝟙 (K a b)) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫ liftedEnrichedPrism a b =
      SSet.const (ULift.up ((coherentNerveVertexEquiv A).symm c))) :
    (lift (𝟙 (K a b)) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫ enrichedFamilyPrism F a b =
      SSet.const (functionSpaceVertexEquiv (T (B := B)) spaces.{u} (liftedSimplicialNerveMap (labelAtObject F c))) := by
  let j : K a b ⟶ K a b ⊗ (Δ[1] : SSet.{u+1}) :=
    lift (𝟙 (K a b)) (SSet.const (stdSimplex.obj₀Equiv.symm i))
  apply uncurry_injective
  rw [uncurry_natural_left, enrichedFamilyPrism, uncurry_curry,
    const_functionSpaceVertexEquiv_uncurry]
  change (T (B := B) ◁ j) ≫ _ = _
  rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc, he]
  have hh : (β_ (T (B := B)) (K a b)).hom ≫
      ((SSet.const (ULift.up ((coherentNerveVertexEquiv A).symm c)) : K a b ⟶ S (A := A)) ▷ (T (B := B))) =
      fst (T (B := B)) (K a b) ≫ lift (SSet.const (ULift.up ((coherentNerveVertexEquiv A).symm c))) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc, SSet.comp_const]
    · simp [Category.assoc]
  rw [← Category.assoc, hh, Category.assoc, liftedProductNerveLabel_atSource]

theorem enrichedFamilyPrism_zero :
    SSet.ι₀ ≫ enrichedFamilyPrism F a b =
      SSet.const (functionSpaceVertexEquiv (T (B := B)) spaces.{u} (liftedSimplicialNerveMap (labelAtObject F a))) :=
  enrichedFamilyPrism_endpoint F a b 0 a (liftedEnrichedPrism_zero a b)

theorem enrichedFamilyPrism_one :
    SSet.ι₁ ≫ enrichedFamilyPrism F a b =
      SSet.const (functionSpaceVertexEquiv (T (B := B)) spaces.{u} (liftedSimplicialNerveMap (labelAtObject F b))) :=
  enrichedFamilyPrism_endpoint F a b 1 b (liftedEnrichedPrism_one a b)

set_option backward.isDefEq.respectTransparency false in
theorem enrichedFamilyPrism_pre {B' : SmallSimplicialCategory.{u}} (i : B' ⟶ B) :
    enrichedFamilyPrism F a b ≫ (pre (U.map (N.map i))).app spaces.{u} =
      enrichedFamilyPrism ((SimplicialCategoryProduct.map (𝟙 A) i).comp SSet.{u} F) a b := by
  apply uncurry_injective
  rw [uncurry_pre_app, enrichedFamilyPrism, enrichedFamilyPrism,
    uncurry_curry, uncurry_curry, BraidedCategory.braiding_naturality_left_assoc]
  rw [whisker_exchange_assoc, ← liftedProductNerveLabel_precomp F (𝟙 A) i, N.map_id, U.map_id,
    id_tensorHom]


set_option backward.isDefEq.respectTransparency false in
theorem enrichedFamilyPrism_eval (c : B) :
    enrichedFamilyPrism F a b ≫ evalAtVertex
      (ULift.up ((coherentNerveVertexEquiv B).symm c)) spaces.{u} =
        liftedEnrichedPrism a b ≫
          liftedSimplicialNerveMap ((pair (𝟙 A) (constantLabel A B c)).comp SSet.{u} F) := by
  let v : (T (B := B)) _⦋0⦌ := ULift.up ((coherentNerveVertexEquiv B).symm c)
  rw [comp_evalAtVertex, enrichedFamilyPrism, uncurry_curry]
  have h : lift (SSet.const v) (𝟙 (K a b ⊗ (Δ[1] : SSet.{u+1}))) ≫
      (β_ (T (B := B)) (K a b ⊗ Δ[1])).hom ≫ (liftedEnrichedPrism a b ▷ _) =
        liftedEnrichedPrism a b ≫ lift (𝟙 _) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc,
        lift_snd_assoc, Category.id_comp, lift_fst, Category.comp_id]
    · simp only [Category.assoc, whiskerRight_snd, braiding_hom_snd, lift_fst, lift_snd, SSet.comp_const]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ (β_ _ _).hom, h, Category.assoc,
    liftedProductNerveLabel_atTarget]

end
end HigherToposTheory
