module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollagePrismComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedCoherentCylinder
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageMappingSpan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedCylinderMapping
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageEnrichedFamily
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.EnrichedFamilyPrism
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev O := NativeCoherentOpposite.O

variable {D : SmallSimplicialCategory.{u}} (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)

/-- The actual uncurried enriched Hom on the coherent nerve model, curried in
the representing-object variable. -/
def coherentCovariantEmbedding :
    U.obj (N.obj (O D)) ⟶ (ihom (U.obj (N.obj D))).obj spaces.{u} :=
  curry ((β_ (U.obj (N.obj D)) (U.obj (N.obj (O D)))).hom ≫
    liftedProductNerveLabel (coherentTwoVariableHom D hD))

set_option backward.isDefEq.respectTransparency false in
theorem coherentCovariantEmbedding_vertex (x : D) :
    (coherentCovariantEmbedding hD).app (op ⦋0⦌) (ULift.up ((coherentNerveVertexEquiv (O D)).symm (op x))) =
      functionSpaceVertexEquiv _ _ (liftedSimplicialNerveMap (covariantHomLabel x hD)) := by
  let a : U.obj (N.obj (O D)) _⦋0⦌ := ULift.up ((coherentNerveVertexEquiv (O D)).symm (op x))
  apply yonedaEquiv.symm.injective
  change yonedaEquiv.symm ((coherentCovariantEmbedding hD).app (op ⦋0⦌) a) = _
  have h : yonedaEquiv.symm ((coherentCovariantEmbedding hD).app (op ⦋0⦌) a) =
      (SSet.const a : Δ[0] ⟶ _) ≫ coherentCovariantEmbedding hD := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_const]
  rw [h]
  apply uncurry_injective
  rw [uncurry_functionSpaceVertex, uncurry_natural_left, coherentCovariantEmbedding, uncurry_curry]
  have hswap : U.obj (N.obj D) ◁ (SSet.const a : Δ[0] ⟶ _) ≫
      (β_ (U.obj (N.obj D)) (U.obj (N.obj (O D)))).hom =
      fst (U.obj (N.obj D)) (Δ[0] : SSet.{u+1}) ≫ lift (SSet.const a) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, braiding_hom_fst, whiskerLeft_snd,
        lift_fst, SSet.comp_const]
    · simp only [Category.assoc, braiding_hom_snd, whiskerLeft_fst,
        lift_snd, Category.comp_id]
  rw [← Category.assoc, hswap, Category.assoc, liftedProductNerveLabel_atSource]
  rfl

variable (x y : D)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedEnrichedPrism_arrowOpp :
    liftedEnrichedPrism (A := SimplicialWalkingArrow.asSCat (y ⟶[SSet.{u}] x)) (a₀ x y) (a₁ x y) ≫ U.map (N.map (arrowOpp x y)) =
      liftedEnrichedPrism (A := O D) (op x) (op y) := by
  let A := arrowOpp x y
  have h := coherentHomCylinder_naturality A (a₀ x y) (a₁ x y)
  change ((𝟙 (y ⟶[SSet.{u}] x)) ▷ (Δ[1] : SSet.{u})) ≫
      coherentHomCylinder (C := O D) (op x) (op y) =
    coherentHomCylinder (a₀ x y) (a₁ x y) ≫ N.map A at h
  rw [id_whiskerRight, Category.id_comp] at h
  change ((liftCylinderIso.{u,u+1} _).inv ≫ U.map (coherentHomCylinder (a₀ x y) (a₁ x y))) ≫ U.map (N.map A) = _
  rw [Category.assoc, ← Functor.map_comp, ← h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coherentCovariantEmbedding_prism :
    enrichedFamilyPrism (baseFamilyLabel x y hD) (a₀ x y) (a₁ x y) =
      liftedEnrichedPrism (A := O D) (op x) (op y) ≫ coherentCovariantEmbedding hD := by
  let s := liftedEnrichedPrism (A := SimplicialWalkingArrow.asSCat (y ⟶[SSet.{u}] x)) (a₀ x y) (a₁ x y)
  let g := U.map (N.map (arrowOpp x y))
  have h : liftedEnrichedPrism (A := O D) (op x) (op y) = s ≫ g :=
    (liftedEnrichedPrism_arrowOpp x y).symm
  rw [h, Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_left, enrichedFamilyPrism, coherentCovariantEmbedding, uncurry_curry,
    uncurry_natural_left, uncurry_curry, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right_assoc]
  have hF := liftedProductNerveLabel_precomp (coherentTwoVariableHom D hD) (arrowOpp x y) (𝟙 D)
  change (U.map (N.map (arrowOpp x y)) ⊗ₘ U.map (N.map (𝟙 D))) ≫ _ =
    liftedProductNerveLabel (baseFamilyLabel x y hD) at hF
  rw [N.map_id, U.map_id, tensorHom_id] at hF
  change (β_ (U.obj (N.obj D)) _).hom ≫ s ▷ _ ≫ liftedProductNerveLabel (baseFamilyLabel x y hD) =
    (β_ (U.obj (N.obj D)) _).hom ≫ (s ≫ g) ▷ _ ≫ liftedProductNerveLabel _
  rw [← hF, comp_whiskerRight, Category.assoc]


set_option backward.isDefEq.respectTransparency false in
/-- The map on the original right mapping spaces of the covariant model is
a geometric equivalence, through the single enriched family on the collage. -/
theorem coherentCovariantEmbedding_rightMap_geometric :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap (coherentCovariantEmbedding hD)
      (av (op x : O D)) (bv (op y : O D))) := by
  let a : O D := op x
  let b : O D := op y
  let m := liftedEnrichedCylinder a b
  let n := collageRepresentableCylinder x y hD
  let t := coherentCovariantEmbedding hD
  let i := (pre (inclusion x)).app spaces.{u}
  let j := evalAtVertex (collageSourceVertex x) spaces.{u}
  let c := f x hD
  let d := g x (other y hD)
  let : (N.obj (O D)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ (fun a b ↦ hD b.unop a.unop)
  let : (N.obj D).Quasicategory := nerve_quasicategory_of_locallyKan D hD
  let : (Q x).Quasicategory := liftedCollageQuasicategory x hD
  let : (U.obj (N.obj (O D))).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h₀ : t.app (op ⦋0⦌) (av a) = i.app (op ⦋0⦌) c :=
    (coherentCovariantEmbedding_vertex hD x).trans (collageRepresentablePrism_old_firstVertex x hD).symm
  have h₁ : t.app (op ⦋0⦌) (bv b) = i.app (op ⦋0⦌) d :=
    (coherentCovariantEmbedding_vertex hD y).trans (collageRepresentablePrism_old_secondVertex x y hD).symm
  refine geometric_cylinderMappingFiberMap_of_span t i j (av a) (bv b) c d h₀ h₁ m n
    (liftedEnrichedCylinder_geometric a b (hD y x))
    (geometric_collageRightMapping_old x hD (other y hD))
    (geometric_collageRightMapping_point x hD (other y hD))
    (collageRepresentableCylinder_addedPoint_geometric x y hD) ?_
  apply (cylinderPrismEquiv _ _).injective
  apply Subtype.ext
  rw [cylinderPrismEquiv_val, cylinderPrismEquiv_val, ← Category.assoc,
    cylinderPrism_transport h₀ h₁, familyPrism_postcomp, familyPrism_postcomp,
    liftedEnrichedCylinder_prism, collageRepresentableCylinder_prism]
  exact (coherentCovariantEmbedding_prism hD x y).symm.trans (collageRepresentablePrism_old x y hD).symm

set_option backward.isDefEq.respectTransparency false in
theorem coherentCovariantEmbedding_geometric
    (a b : (U.obj (N.obj (O D))) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap (coherentCovariantEmbedding hD) a b) := by
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  obtain ⟨b, rfl⟩ := ULift.up_surjective b
  obtain ⟨a, rfl⟩ := (coherentNerveVertexEquiv (O D)).symm.surjective a
  obtain ⟨b, rfl⟩ := (coherentNerveVertexEquiv (O D)).symm.surjective b
  exact coherentCovariantEmbedding_rightMap_geometric hD a.unop b.unop

end
end HigherToposTheory
