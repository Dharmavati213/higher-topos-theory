module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.EnrichedFamilyPrism
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedCoherentCylinder
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageMappingSpan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageEnrichedFamily
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedCylinderMapping
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct (pair π₁ π₂)

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}

variable {D : SmallSimplicialCategory.{u}} (x y : D)
  (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)

private abbrev WLabel := SimplicialWalkingArrow.asSCat (y ⟶[SSet.{u}] x)
private abbrev Z := U.obj (y ⟶[SSet.{u}] x)
private abbrev I := (Δ[1] : SSet.{u+1})
private abbrev other := liftedSimplicialNerveMap (covariantHomLabel y hD)
private abbrev fam := collageEnrichedFamily (C := S₀) x y hD

set_option backward.isDefEq.respectTransparency false in
private theorem liftedNerveMap_precomp {A B : SmallSimplicialCategory.{u}}
    (f : A ⟶ B) (g : EnrichedFunctor SSet.{u} B KanCat.{u}) :
    U.map (N.map f) ≫ liftedSimplicialNerveMap g = liftedSimplicialNerveMap (f.comp SSet.{u} g) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a⟩
  change (a.comp SSet.{u} f).comp SSet.{u} g = a.comp SSet.{u} (f.comp SSet.{u} g)
  exact EnrichedFunctor.comp_assoc _ _ _

/-- The original representable family, regarded as a prism in the absolute
diagram simplicial set of the collage. -/
def collageRepresentablePrism : Z x y ⊗ I ⟶ (ihom (Q x)).obj spaces.{u} :=
  enrichedFamilyPrism (fam x y hD) (a₀ x y) (a₁ x y)

set_option backward.isDefEq.respectTransparency false in
theorem collageRepresentablePrism_zero :
    SSet.ι₀ ≫ collageRepresentablePrism x y hD = SSet.const (f x hD) := by
  rw [collageRepresentablePrism, enrichedFamilyPrism_zero (fam x y hD) (a₀ x y) (a₁ x y)]
  change SSet.const (functionSpaceVertexEquiv (Q x) spaces.{u}
    (liftedSimplicialNerveMap (familyAt (C := S₀) x y hD (a₀ x y)))) = _
  rw [familyAt_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem collageRepresentablePrism_one :
    SSet.ι₁ ≫ collageRepresentablePrism x y hD = SSet.const (g x (other y hD)) := by
  rw [collageRepresentablePrism, enrichedFamilyPrism_one (fam x y hD) (a₀ x y) (a₁ x y)]
  change SSet.const (functionSpaceVertexEquiv (Q x) spaces.{u}
    (liftedSimplicialNerveMap (familyAt (C := S₀) x y hD (a₁ x y)))) = _
  rw [familyAt_one, ← liftedNerveMap_precomp]

/-- The actual cylinder-mapping family between the original collage labels. -/
def collageRepresentableCylinder :
    Z x y ⟶ cylinderMappingFiber (f x hD) (g x (other y hD)) :=
  (cylinderPrismEquiv _ _).symm
    ⟨collageRepresentablePrism x y hD, collageRepresentablePrism_zero x y hD,
      collageRepresentablePrism_one x y hD⟩

theorem collageRepresentableCylinder_prism :
    cylinderFamilyPrism (collageRepresentableCylinder x y hD) =
      collageRepresentablePrism x y hD := by
  rw [← cylinderPrismEquiv_val, collageRepresentableCylinder, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
theorem collageRepresentablePrism_old :
    collageRepresentablePrism x y hD ≫ (pre (inclusion x)).app spaces.{u} =
      enrichedFamilyPrism (baseFamilyLabel x y hD) (a₀ x y) (a₁ x y) := by
  rw [collageRepresentablePrism]
  change enrichedFamilyPrism (fam x y hD) (a₀ x y) (a₁ x y) ≫
    (pre (U.map (N.map (collageTarget (pointLabel x))))).app spaces.{u} = _
  rw [enrichedFamilyPrism_pre, collageEnrichedFamily_target]

set_option backward.isDefEq.respectTransparency false in
private theorem originalPointObject :
    (collageSourceVertex x) = ULift.up ((coherentNerveVertexEquiv (simplicialCollage (pointLabel x))).symm
      (SimplicialEnrichedCollage.source (pointLabel x) sourceObj)) := by
  apply ULift.ext
  exact (coherentNerveVertexEquiv _).eq_symm_apply.mpr (sourceObj_eq x)

set_option backward.isDefEq.respectTransparency false in
private theorem addedLabelAtPoint :
    (pair (𝟙 (WLabel x y)) (constantLabel (WLabel x y) (simplicialCollage (pointLabel x))
      (SimplicialEnrichedCollage.source (pointLabel x) sourceObj))).comp SSet.{u}
      (fam x y hD) = addedFamilyLabel x y hD := by
  let F := pointLabel x
  let i := collageSource F
  let k := pair (𝟙 (WLabel x y)) (constantLabel (WLabel x y) S₀ sourceObj)
  have hh : pair (𝟙 (WLabel x y)) (constantLabel (WLabel x y) (simplicialCollage F)
      (SimplicialEnrichedCollage.source F sourceObj)) =
      k ≫ SimplicialCategoryProduct.map (𝟙 (WLabel x y)) i := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
    · change _ ≫ π₁ _ _ = _ ≫ π₁ _ _
      simp [k, Category.assoc, SimplicialCategoryProduct.map]
    · change _ ≫ π₂ _ _ = _ ≫ π₂ _ _
      simp only [k, Category.assoc, SimplicialCategoryProduct.map, SimplicialCategoryProduct.pair_π₂]
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
      simp only [eqToHom_refl, Category.comp_id]
      change SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} (i.obj sourceObj) =
        SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} sourceObj ≫ i.map sourceObj sourceObj
      rw [EnrichedFunctor.map_id]
  rw [hh]
  change (k.comp SSet.{u} (SimplicialCategoryProduct.map (𝟙 (WLabel x y)) i)).comp SSet.{u} _ = _
  rw [EnrichedFunctor.comp_assoc, collageEnrichedFamily_source, sourceProductLabel,
    ← EnrichedFunctor.comp_assoc]
  change (k ≫ π₁ (WLabel x y) S₀).comp SSet.{u} _ = _
  dsimp only [k]
  rw [SimplicialCategoryProduct.pair_π₁]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
theorem collageRepresentablePrism_addedPoint :
    collageRepresentablePrism x y hD ≫ evalAtVertex (collageSourceVertex x) spaces.{u} =
      liftedEnrichedPrism (a₀ x y) (a₁ x y) ≫ liftedSimplicialNerveMap (addedFamilyLabel x y hD) := by
  rw [originalPointObject, collageRepresentablePrism, enrichedFamilyPrism_eval, addedLabelAtPoint]


set_option backward.isDefEq.respectTransparency false in
private theorem liftedNerveMap_vertex {B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} B KanCat.{u}) (b : B) :
    (liftedSimplicialNerveMap F).app (op ⦋0⦌) (ULift.up ((coherentNerveVertexEquiv B).symm b)) =
      spaces.ofKan (F.obj b) := by
  apply spaces.vertexEquiv.injective
  change F.obj (((coherentNerveVertexEquiv B).symm b).obj ⟨⟨0⟩⟩) =
    spaces.vertexEquiv (spaces.vertexEquiv.symm (F.obj b))
  rw [Equiv.apply_symm_apply, ← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem collageRetraction_atPoint :
    (r x).app (op ⦋0⦌) (collageSourceVertex x) = ULift.up ((coherentNerveVertexEquiv D).symm x) := by
  rw [originalPointObject]
  apply ULift.ext
  exact nerveMap_vertex_of_object (collageRetraction (pointLabel x))
    (SimplicialEnrichedCollage.source (pointLabel x) sourceObj)

set_option backward.isDefEq.respectTransparency false in
theorem collageRepresentableCylinder_addedPoint_geometric :
    simplicialGeometricWeakEquivalences (collageRepresentableCylinder x y hD ≫
      cylinderMappingFiberMap (evalAtVertex (collageSourceVertex x) spaces.{u}) (f x hD) (g x (other y hD))) := by
  let : (y ⟶[SSet.{u}] x).KanComplex := hD y x
  let : (N.obj (WLabel x y)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ (walkingArrow_kanHom _)
  let A₀ := addedFamilyLabel x y hD
  let E := evalAtVertex (collageSourceVertex x) spaces.{u}
  let e := liftedSimplicialNerveMap A₀
  let a : WLabel x y := a₀ x y
  let b : WLabel x y := a₁ x y
  let c := av a
  let d := bv b
  have ha : E.app (op ⦋0⦌) (f x hD) = e.app (op ⦋0⦌) c := by
    rw [liftedNerveMap_vertex A₀ a]
    change (evalAtVertex (collageSourceVertex x) spaces.{u}).app (op ⦋0⦌) (f x hD) =
      spaces.ofKan onePointSpace.{u}
    rw [eval_functionSpaceVertex, liftedCollageCover_point]
  have hb : E.app (op ⦋0⦌) (g x (other y hD)) = e.app (op ⦋0⦌) d := by
    rw [liftedNerveMap_vertex A₀ b]
    change (evalAtVertex (collageSourceVertex x) spaces.{u}).app (op ⦋0⦌) (g x (other y hD)) =
      spaces.ofKan (τ₁ x y hD)
    rw [eval_functionSpaceVertex]
    change (other y hD).app (op ⦋0⦌) ((r x).app (op ⦋0⦌) (collageSourceVertex x)) = _
    rw [collageRetraction_atPoint, liftedNerveMap_vertex _ x]
    rfl
  let m := collageRepresentableCylinder x y hD ≫ cylinderMappingFiberMap E (f x hD) (g x (other y hD))
  have hm : m ≫ eqToHom (by rw [ha, hb]) =
      liftedEnrichedCylinder a b ≫ cylinderMappingFiberMap e c d := by
    apply (cylinderPrismEquiv _ _).injective
    apply Subtype.ext
    rw [cylinderPrismEquiv_val, cylinderPrismEquiv_val, cylinderPrism_transport ha hb,
      familyPrism_postcomp, familyPrism_postcomp, collageRepresentableCylinder_prism,
      liftedEnrichedCylinder_prism, collageRepresentablePrism_addedPoint]
  have hT : IsIso (A₀.map a b) := by
    change IsIso ((unitNatIso (C := SSet.{u})).hom.app (y ⟶[SSet.{u}] x))
    infer_instance
  have hGeom := liftedEnrichedCylinder_post_geometric a b (hD y x) A₀ hT
  rw [← hm, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at hGeom
  exact hGeom


set_option backward.isDefEq.respectTransparency false in
theorem collageRepresentablePrism_old_firstVertex :
    ((pre (inclusion x)).app spaces.{u}).app (op ⦋0⦌) (f x hD) =
      functionSpaceVertexEquiv _ _ (liftedSimplicialNerveMap (covariantHomLabel x hD)) := by
  rw [functionSpaceVertexEquiv_pre]
  apply congrArg (functionSpaceVertexEquiv _ _)
  change U.map (N.map (collageTarget (pointLabel x))) ≫ liftedCollageCover x hD = _
  rw [liftedCollageCover, liftedNerveMap_precomp, covariantHomCollageLabel_target]

set_option backward.isDefEq.respectTransparency false in
theorem collageRepresentablePrism_old_secondVertex :
    ((pre (inclusion x)).app spaces.{u}).app (op ⦋0⦌) (g x (other y hD)) =
      functionSpaceVertexEquiv _ _ (other y hD) := by
  rw [functionSpaceVertexEquiv_pre]
  apply congrArg (functionSpaceVertexEquiv _ _)
  change U.map (N.map (collageTarget (pointLabel x))) ≫
    U.map (N.map (collageRetraction (pointLabel x))) ≫ other y hD = _
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, collageTarget_comp_retraction,
    N.map_id, U.map_id, Category.id_comp]

end
end HigherToposTheory
