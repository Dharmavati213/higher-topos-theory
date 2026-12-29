module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProduct
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality

/-!
# Sections of parametrized fat undercategories

The comparison used in the proof of HTT Lemma 4.3.2.12, printed pp. 280–281,
identifies the fat undercategory in a functor simplicial set with a space
of sections. Both comparisons are computed on the actual fat-join pieces.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

noncomputable section

variable {K A B D E S T : SSet.{u}}

@[reassoc]
private theorem swap_whisker {X Y Z : SSet.{u}} (f : X ⟶ Y) :
    (f ▷ Z) ≫ (β_ Y Z).hom = (β_ X Z).hom ≫ (Z ◁ f) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

@[reassoc]
private theorem swap_whisker_base {X Y Z : SSet.{u}} (f : X ⟶ Y) :
    (Z ◁ f) ≫ (β_ Z Y).hom = (β_ Z X).hom ≫ (f ▷ Z) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Uncurrying a diagram presents it as a map of product families. -/
def parameterHomEquiv (S A D : SSet.{u}) :
    (A ⟶ (ihom S).obj D) ≃ (constantShape A S ⟶ constantShape D S) where
  toFun q := Over.homMk (lift ((β_ A S).hom ≫ uncurry q) (snd A S)) (by simp)
  invFun q := curry ((β_ S A).hom ≫ q.left ≫ fst D S)
  left_inv q := by
    simp [← Category.assoc (β_ S A).hom (β_ A S).hom]
  right_inv q := by
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · simp [← Category.assoc (β_ A S).hom (β_ S A).hom]
    · exact (lift_snd _ _).trans (Over.w q).symm

@[reassoc]
theorem parameterHomEquiv_left_fst (q : A ⟶ (ihom S).obj D) :
    (parameterHomEquiv S A D q).left ≫ fst D S = (β_ A S).hom ≫ uncurry q := by
  exact lift_fst _ _

theorem parameterHomEquiv_precomp (f : A ⟶ B) (q : B ⟶ (ihom S).obj D) :
    parameterHomEquiv S A D (f ≫ q) =
      constantShapeMap S f ≫ parameterHomEquiv S B D q := by
  apply Over.OverMorphism.ext
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Over.comp_left, constantShapeMap_left, Category.assoc,
      parameterHomEquiv_left_fst, uncurry_natural_left, swap_whisker_assoc]
  · exact (Over.w _).trans (Over.w _).symm

theorem parameterHomEquiv_postcomp (q : A ⟶ (ihom S).obj D) (p : D ⟶ E) :
    parameterHomEquiv S A E (q ≫ (ihom S).map p) =
      parameterHomEquiv S A D q ≫ constantShapeMap S p := by
  apply Over.OverMorphism.ext
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Over.comp_left, constantShapeMap_left, Category.assoc,
      parameterHomEquiv_left_fst, uncurry_natural_right, whiskerRight_fst]
    rw [parameterHomEquiv_left_fst_assoc]
  · exact (Over.w _).trans (Over.w _).symm

theorem parameterHomEquiv_restrict (q : A ⟶ (ihom S).obj D) (s : T ⟶ S) :
    (parameterHomEquiv T A D (q ≫ (pre s).app D)).left ≫ D ◁ s =
      (A ◁ s) ≫ (parameterHomEquiv S A D q).left := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, parameterHomEquiv_left_fst,
      uncurry_pre_app, swap_whisker_base_assoc]
  · have ht : (parameterHomEquiv T A D (q ≫ (pre s).app D)).left ≫ snd D T = snd A T := Over.w _
    have hs : (parameterHomEquiv S A D q).left ≫ snd D S = snd A S := Over.w _
    rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, ht, Category.assoc, hs, whiskerLeft_snd]

open RelativeFatJoin

private abbrev productPair (K A S : SSet.{u}) := pairs (constantShape K S) (constantShape A S)

private def pairCoordinates (K A S : SSet.{u}) :
    productPair K A S ⟶ K ⊗ A :=
  lift (first _ _ ≫ fst K S) (second _ _ ≫ fst A S)

private def pairOverIso (K A S : SSet.{u}) : productPair K A S ≅ (K ⊗ A) ⊗ S where
  hom := lift (pairCoordinates K A S) (first _ _ ≫ snd K S)
  inv := pullback.lift (lift (fst _ _ ≫ fst K A) (snd _ _))
    (lift (fst _ _ ≫ snd K A) (snd _ _)) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pairCoordinates, first, second]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [pairCoordinates, first, second]
      · simpa [first] using (pullback.condition (f := snd K S) (g := snd A S))
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pairCoordinates, first, second]
    · simp [first]

private def swapMiddleIso (X S I : SSet.{u}) : (X ⊗ S) ⊗ I ≅ (X ⊗ I) ⊗ S where
  hom := lift (lift (fst _ _ ≫ fst X S) (snd _ _)) (fst _ _ ≫ snd X S)
  inv := lift (lift (fst _ _ ≫ fst X I) (snd _ _)) (fst _ _ ≫ snd X I)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp

private def cylinderProductIso (K A S : SSet.{u}) :
    cylinder (constantShape K S) (constantShape A S) ≅ ((K ⊗ A) ⊗ Δ[1]) ⊗ S :=
  ((tensorRight Δ[1]).mapIso (pairOverIso K A S)) ≪≫ swapMiddleIso (K ⊗ A) S Δ[1]

private theorem ι₀_cylinderProductIso (K A S : SSet.{u}) :
    SSet.ι₀ ≫ (cylinderProductIso K A S).hom =
      (pairOverIso K A S).hom ≫ ((SSet.ι₀ : K ⊗ A ⟶ (K ⊗ A) ⊗ Δ[1]) ▷ S) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [cylinderProductIso, swapMiddleIso, pairOverIso]
    · simp [cylinderProductIso, swapMiddleIso, pairOverIso]
  · simp [cylinderProductIso, swapMiddleIso, pairOverIso]

private theorem ι₁_cylinderProductIso (K A S : SSet.{u}) :
    SSet.ι₁ ≫ (cylinderProductIso K A S).hom =
      (pairOverIso K A S).hom ≫ ((SSet.ι₁ : K ⊗ A ⟶ (K ⊗ A) ⊗ Δ[1]) ▷ S) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [cylinderProductIso, swapMiddleIso, pairOverIso]
    · simp [cylinderProductIso, swapMiddleIso, pairOverIso]
  · simp [cylinderProductIso, swapMiddleIso, pairOverIso]

private theorem pairOverIso_first (K A S : SSet.{u}) :
    (pairOverIso K A S).hom ≫ (fst K A ▷ S) = first (constantShape K S) (constantShape A S) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pairOverIso, pairCoordinates]

private theorem pairOverIso_second (K A S : SSet.{u}) :
    (pairOverIso K A S).hom ≫ (snd K A ▷ S) = second (constantShape K S) (constantShape A S) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [pairOverIso, pairCoordinates]
  · simpa [pairOverIso, first, second] using (pullback.condition (f := snd K S) (g := snd A S))

private def cylinderOverToProduct (K A S : SSet.{u}) :
    cylinderOver (constantShape K S) (constantShape A S) ⟶
      constantShape ((K ⊗ A) ⊗ Δ[1]) S :=
  Over.homMk (cylinderProductIso K A S).hom (by
    simp [cylinderProductIso, swapMiddleIso, pairOverIso, cylinderProjection])

private def constantFatJoinHom (K A S : SSet.{u}) :
    RelativeFatJoin.obj (constantShape K S) (constantShape A S) ⟶ constantShape (fatJoin K A) S :=
  descOver _ _ (constantShapeMap S (fatJoinInl K A))
    (cylinderOverToProduct K A S ≫ constantShapeMap S (fatJoinCylinder K A))
    (constantShapeMap S (fatJoinInr K A))
    (by
      simp only [Over.comp_left, cylinderOverToProduct, Over.homMk_left, constantShapeMap_left]
      rw [← Category.assoc, ι₀_cylinderProductIso, Category.assoc, ← comp_whiskerRight,
        ι₀_fatJoinCylinder, comp_whiskerRight, ← Category.assoc, pairOverIso_first])
    (by
      simp only [Over.comp_left, cylinderOverToProduct, Over.homMk_left, constantShapeMap_left]
      rw [← Category.assoc, ι₁_cylinderProductIso, Category.assoc, ← comp_whiskerRight,
        ι₁_fatJoinCylinder, comp_whiskerRight, ← Category.assoc, pairOverIso_second])

private theorem product_lower_isPushout (K A S : SSet.{u}) :
    IsPushout ((SSet.ι₀ : K ⊗ A ⟶ _) ▷ S) (fst K A ▷ S)
      (pushout.inl (SSet.ι₀ : K ⊗ A ⟶ _) (fst K A) ▷ S)
      (pushout.inr (SSet.ι₀ : K ⊗ A ⟶ _) (fst K A) ▷ S) :=
  (tensorRight S).map_isPushout (IsPushout.of_hasPushout _ _)

private theorem product_fatJoin_isPushout (K A S : SSet.{u}) :
    IsPushout (fatJoinUpperEnd K A ▷ S) (snd K A ▷ S)
      (pushout.inl (fatJoinUpperEnd K A) (snd K A) ▷ S)
      (pushout.inr (fatJoinUpperEnd K A) (snd K A) ▷ S) :=
  (tensorRight S).map_isPushout (IsPushout.of_hasPushout _ _)

private theorem product_fatJoin_hom_ext {Z : SSet.{u}} {f g : fatJoin K A ⊗ S ⟶ Z}
    (hl : fatJoinInl K A ▷ S ≫ f = fatJoinInl K A ▷ S ≫ g)
    (hm : fatJoinCylinder K A ▷ S ≫ f = fatJoinCylinder K A ▷ S ≫ g)
    (hr : fatJoinInr K A ▷ S ≫ f = fatJoinInr K A ▷ S ≫ g) : f = g := by
  apply (product_fatJoin_isPushout K A S).hom_ext
  · apply (product_lower_isPushout K A S).hom_ext
    · simpa only [fatJoinCylinder, comp_whiskerRight, Category.assoc] using hm
    · simpa only [fatJoinInl, comp_whiskerRight, Category.assoc] using hl
  · exact hr

private def constantFatJoinInvLeft (K A S : SSet.{u}) :
    fatJoin K A ⊗ S ⟶ carrier (constantShape K S) (constantShape A S) :=
  (product_fatJoin_isPushout K A S).desc
    ((product_lower_isPushout K A S).desc
      ((cylinderProductIso K A S).inv ≫ middle _ _) (inl (constantShape K S) (constantShape A S)) (by
        change SSet.ι₀ ▷ S ≫ (cylinderProductIso K A S).inv ≫ middle _ _ =
          fst K A ▷ S ≫ inl (constantShape K S) (constantShape A S)
        apply (cancel_epi (pairOverIso K A S).hom).1
        rw [← Category.assoc, ← ι₀_cylinderProductIso, Category.assoc,
          Iso.hom_inv_id_assoc, ι₀_middle, ← Category.assoc _ (fst K A ▷ S), pairOverIso_first]))
    (inr (constantShape K S) (constantShape A S)) (by
      rw [fatJoinUpperEnd, comp_whiskerRight, Category.assoc, IsPushout.inl_desc]
      change SSet.ι₁ ▷ S ≫ (cylinderProductIso K A S).inv ≫ middle _ _ =
        snd K A ▷ S ≫ inr (constantShape K S) (constantShape A S)
      apply (cancel_epi (pairOverIso K A S).hom).1
      rw [← Category.assoc, ← ι₁_cylinderProductIso, Category.assoc,
        Iso.hom_inv_id_assoc, ι₁_middle, ← Category.assoc _ (snd K A ▷ S), pairOverIso_second])

private theorem productInl_constantFatJoinInvLeft (K A S : SSet.{u}) :
    fatJoinInl K A ▷ S ≫ constantFatJoinInvLeft K A S = inl (constantShape K S) (constantShape A S) := by
  rw [fatJoinInl, comp_whiskerRight, Category.assoc, constantFatJoinInvLeft,
    IsPushout.inl_desc, IsPushout.inr_desc]

private theorem productMiddle_constantFatJoinInvLeft (K A S : SSet.{u}) :
    fatJoinCylinder K A ▷ S ≫ constantFatJoinInvLeft K A S =
      (cylinderProductIso K A S).inv ≫ middle (constantShape K S) (constantShape A S) := by
  rw [fatJoinCylinder, comp_whiskerRight, Category.assoc, constantFatJoinInvLeft,
    IsPushout.inl_desc, IsPushout.inl_desc]

private theorem productInr_constantFatJoinInvLeft (K A S : SSet.{u}) :
    fatJoinInr K A ▷ S ≫ constantFatJoinInvLeft K A S = inr (constantShape K S) (constantShape A S) :=
  by rw [fatJoinInr, constantFatJoinInvLeft, IsPushout.inr_desc]

private def constantFatJoinInv (K A S : SSet.{u}) :
    constantShape (fatJoin K A) S ⟶ RelativeFatJoin.obj (constantShape K S) (constantShape A S) :=
  Over.homMk (constantFatJoinInvLeft K A S) (by
    change constantFatJoinInvLeft K A S ≫ RelativeFatJoin.projection
      (constantShape K S) (constantShape A S) = snd (fatJoin K A) S
    apply product_fatJoin_hom_ext
    · rw [← Category.assoc, productInl_constantFatJoinInvLeft, inl_projection, whiskerRight_snd]
      rfl
    · rw [← Category.assoc, productMiddle_constantFatJoinInvLeft, Category.assoc, middle_projection,
        whiskerRight_snd]
      apply (cancel_epi (cylinderProductIso K A S).hom).1
      rw [Iso.hom_inv_id_assoc]
      exact (Over.w (cylinderOverToProduct K A S)).symm
    · rw [← Category.assoc, productInr_constantFatJoinInvLeft, inr_projection, whiskerRight_snd]
      rfl)

private theorem inl_constantFatJoinHom (K A S : SSet.{u}) :
    inlOver (constantShape K S) (constantShape A S) ≫ constantFatJoinHom K A S =
      constantShapeMap S (fatJoinInl K A) :=
  inlOver_descOver _ _ _ _ _ _ _

@[reassoc]
private theorem middle_constantFatJoinHom (K A S : SSet.{u}) :
    middleOver (constantShape K S) (constantShape A S) ≫ constantFatJoinHom K A S =
      cylinderOverToProduct K A S ≫ constantShapeMap S (fatJoinCylinder K A) :=
  middleOver_descOver _ _ _ _ _ _ _

private theorem inr_constantFatJoinHom (K A S : SSet.{u}) :
    inrOver (constantShape K S) (constantShape A S) ≫ constantFatJoinHom K A S =
      constantShapeMap S (fatJoinInr K A) :=
  inrOver_descOver _ _ _ _ _ _ _

/-- The relative fat join of two product families is the product family of their fat join. -/
def constantFatJoinIso (K A S : SSet.{u}) :
    RelativeFatJoin.obj (constantShape K S) (constantShape A S) ≅ constantShape (fatJoin K A) S where
  hom := constantFatJoinHom K A S
  inv := constantFatJoinInv K A S
  hom_inv_id := by
    apply hom_ext_over
    · rw [← Category.assoc, inl_constantFatJoinHom, Category.comp_id]
      apply Over.OverMorphism.ext
      simpa only [Over.comp_left, constantShapeMap_left, inlOver_left, constantFatJoinInv, Over.homMk_left] using productInl_constantFatJoinInvLeft K A S
    · rw [← Category.assoc, middle_constantFatJoinHom, Category.comp_id]
      apply Over.OverMorphism.ext
      change ((cylinderProductIso K A S).hom ≫ fatJoinCylinder K A ▷ S) ≫
        constantFatJoinInvLeft K A S = _
      rw [Category.assoc, productMiddle_constantFatJoinInvLeft, Iso.hom_inv_id_assoc]
      rfl
    · rw [← Category.assoc, inr_constantFatJoinHom, Category.comp_id]
      apply Over.OverMorphism.ext
      simpa only [Over.comp_left, constantShapeMap_left, inrOver_left, constantFatJoinInv, Over.homMk_left] using productInr_constantFatJoinInvLeft K A S
  inv_hom_id := by
    apply Over.OverMorphism.ext
    change constantFatJoinInvLeft K A S ≫ (constantFatJoinHom K A S).left = 𝟙 (fatJoin K A ⊗ S)
    apply product_fatJoin_hom_ext
    · rw [← Category.assoc, productInl_constantFatJoinInvLeft, Category.comp_id]
      simpa only [Over.comp_left, inlOver_left, constantShapeMap_left] using
        congrArg (·.left) (inl_constantFatJoinHom K A S)
    · rw [← Category.assoc, productMiddle_constantFatJoinInvLeft, Category.assoc, Category.comp_id]
      have h : middle (constantShape K S) (constantShape A S) ≫ (constantFatJoinHom K A S).left =
          (cylinderProductIso K A S).hom ≫ fatJoinCylinder K A ▷ S := by
        simpa only [Over.comp_left, middleOver_left, constantShapeMap_left, cylinderOverToProduct, Over.homMk_left] using
          congrArg (·.left) (middle_constantFatJoinHom K A S)
      rw [h, Iso.inv_hom_id_assoc]
    · rw [← Category.assoc, productInr_constantFatJoinInvLeft, Category.comp_id]
      simpa only [Over.comp_left, inrOver_left, constantShapeMap_left] using
        congrArg (·.left) (inr_constantFatJoinHom K A S)

@[reassoc]
theorem inl_constantFatJoinIso_hom (K A S : SSet.{u}) :
    inlOver (constantShape K S) (constantShape A S) ≫ (constantFatJoinIso K A S).hom =
      constantShapeMap S (fatJoinInl K A) := by
  exact inl_constantFatJoinHom K A S

@[reassoc]
theorem inr_constantFatJoinIso_hom (K A S : SSet.{u}) :
    inrOver (constantShape K S) (constantShape A S) ≫ (constantFatJoinIso K A S).hom =
      constantShapeMap S (fatJoinInr K A) := by
  exact inr_constantFatJoinHom K A S

private theorem constantShapeMap_comp (S : SSet.{u}) (f : A ⟶ B) (g : B ⟶ D) :
    constantShapeMap S (f ≫ g) = constantShapeMap S f ≫ constantShapeMap S g := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, constantShapeMap_left, comp_whiskerRight]

@[reassoc]
private theorem cylinderProductIso_naturality (K S : SSet.{u}) (f : A ⟶ B) :
    (cylinderMapRight (constantShape K S) (constantShape A S) (constantShapeMap S f)).left ≫
        (cylinderProductIso K B S).hom =
      (cylinderProductIso K A S).hom ≫ (((K ◁ f) ▷ Δ[1]) ▷ S) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [cylinderMapRight_left, cylinderProductIso, swapMiddleIso, pairOverIso, pairCoordinates]
    · simp [cylinderMapRight_left, cylinderProductIso, swapMiddleIso, pairOverIso]
  · simp [cylinderMapRight_left, cylinderProductIso, swapMiddleIso, pairOverIso]

/-- The product description respects the actual relative fat join map on probes. -/
@[reassoc]
theorem constantFatJoinIso_naturality (K S : SSet.{u}) (f : A ⟶ B) :
    mapRight (constantShape K S) (constantShape A S) (constantShapeMap S f) ≫ (constantFatJoinIso K B S).hom =
      (constantFatJoinIso K A S).hom ≫ constantShapeMap S (fatJoin.map (𝟙 K) f) := by
  apply hom_ext_over
  · rw [← Category.assoc, inlOver_mapRight, inl_constantFatJoinIso_hom,
      inl_constantFatJoinIso_hom_assoc, ← constantShapeMap_comp, fatJoin.inl_map, Category.id_comp]
  · change middleOver _ _ ≫ mapRight _ _ _ ≫ constantFatJoinHom K B S =
      middleOver _ _ ≫ constantFatJoinHom K A S ≫ _
    rw [middleOver_mapRight_assoc, middle_constantFatJoinHom, middle_constantFatJoinHom_assoc,
      ← constantShapeMap_comp, fatJoin.cylinder_map, id_tensorHom]
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, cylinderOverToProduct, Over.homMk_left, constantShapeMap_left,
      comp_whiskerRight, cylinderProductIso_naturality_assoc]
  · rw [← Category.assoc, inrOver_mapRight, Category.assoc, inr_constantFatJoinIso_hom,
      inr_constantFatJoinIso_hom_assoc, ← constantShapeMap_comp, ← constantShapeMap_comp, fatJoin.inr_map]

private def sectionExtensionEquiv (q : K ⟶ (ihom S).obj D) (A : SSet.{u}) :
    { d : fatJoin K A ⟶ (ihom S).obj D // fatJoinInl K A ≫ d = q } ≃
      { d : RelativeFatJoin.obj (constantShape K S) (constantShape A S) ⟶ constantShape D S //
        inlOver _ _ ≫ d = parameterHomEquiv S K D q } :=
  let e := (parameterHomEquiv S (fatJoin K A) D).trans
    ((constantFatJoinIso K A S).symm.homCongr (Iso.refl (constantShape D S)))
  e.subtypeEquiv (fun d ↦ by
    change (fatJoinInl K A ≫ d = q) ↔
      inlOver _ _ ≫ (constantFatJoinIso K A S).hom ≫ parameterHomEquiv S (fatJoin K A) D d ≫
        𝟙 _ = parameterHomEquiv S K D q
    rw [Category.comp_id, inl_constantFatJoinIso_hom_assoc, ← parameterHomEquiv_precomp,
      (parameterHomEquiv S K D).apply_eq_iff_eq])

/-- An arbitrary probe into the ordinary fat undercategory is a family of
sections of the parametrized fat undercategory over the actual base. -/
def sectionHomEquiv (q : K ⟶ (ihom S).obj D) (A : SSet.{u}) :
    (A ⟶ fatUndercategory q) ≃ (constantShape A S ⟶ obj (parameterHomEquiv S K D q)) :=
  (fatUndercategoryHomEquiv q A).trans
    ((sectionExtensionEquiv q A).trans (homEquiv (parameterHomEquiv S K D q) (constantShape A S)).symm)

/-- The section comparison sends the extension to its literal uncurried family. -/
theorem extend_sectionHomEquiv (q : K ⟶ (ihom S).obj D) (a : A ⟶ fatUndercategory q) :
    extend (parameterHomEquiv S K D q) (sectionHomEquiv q A a) =
      (constantFatJoinIso K A S).hom ≫ parameterHomEquiv S (fatJoin K A) D
        (fatUndercategoryHomEquiv q A a).val := by
  rw [← homEquiv_apply_val]
  change ((homEquiv (parameterHomEquiv S K D q) (constantShape A S))
    ((homEquiv (parameterHomEquiv S K D q) (constantShape A S)).symm
      (sectionExtensionEquiv q A (fatUndercategoryHomEquiv q A a)))).val = _
  rw [Equiv.apply_symm_apply]
  change (constantFatJoinIso K A S).hom ≫ parameterHomEquiv S (fatJoin K A) D
    (fatUndercategoryHomEquiv q A a).val ≫ 𝟙 _ = _
  rw [Category.comp_id]

private theorem extend_injective (q : constantShape K S ⟶ constantShape D S) :
    Function.Injective (extend q (Z := constantShape A S)) :=
  fun a b h ↦ (homEquiv q (constantShape A S)).injective
    (Subtype.ext ((homEquiv_apply_val q a).trans (h.trans (homEquiv_apply_val q b).symm)))

/-- Restricting on the probe commutes with the section comparison. -/
theorem sectionHomEquiv_precomp (q : K ⟶ (ihom S).obj D) (f : A ⟶ B)
    (a : B ⟶ fatUndercategory q) :
    sectionHomEquiv q A (f ≫ a) = constantShapeMap S f ≫ sectionHomEquiv q B a := by
  apply extend_injective _
  rw [extend_sectionHomEquiv, extend_naturality, extend_sectionHomEquiv,
    fatUndercategoryHomEquiv_naturality, parameterHomEquiv_precomp,
    constantFatJoinIso_naturality_assoc]

private theorem extend_eqToHom {J X Z : Over S} {q r : J ⟶ X} (h : q = r) (a : Z ⟶ obj q) :
    extend r (a ≫ eqToHom (congrArg obj h)) = extend q a := by
  subst r
  simp

/-- Postcomposition by a simplicial map is the actual postcomposition by
its product with the identity on the parameter. -/
theorem sectionHomEquiv_postcomp (q : K ⟶ (ihom S).obj D) (p : D ⟶ E)
    (a : A ⟶ fatUndercategory q) :
    sectionHomEquiv (q ≫ (ihom S).map p) A (a ≫ fatUndercategoryPostcomp q ((ihom S).map p)) =
      sectionHomEquiv q A a ≫ postcomp (parameterHomEquiv S K D q) (constantShapeMap S p) ≫
        eqToHom (congrArg obj (parameterHomEquiv_postcomp q p).symm) := by
  apply extend_injective _
  rw [extend_sectionHomEquiv, fatUndercategoryHomEquiv_postcomp, parameterHomEquiv_postcomp,
    ← Category.assoc (sectionHomEquiv q A a), extend_eqToHom, extend_postcomp,
    extend_sectionHomEquiv, Category.assoc]
  exact (parameterHomEquiv_postcomp q p).symm

open LeanFormalizations.Quasicategories

/-- A family of sections over the base, written in either order of the two product factors. -/
def overSectionHomEquiv (X : Over S) (A : SSet.{u}) :
    (constantShape A S ⟶ X) ≃ (A ⟶ sectionSpace X.hom (𝟙 S)) where
  toFun f := (sectionSpaceHomEquiv X.hom (𝟙 S) A).symm
    ⟨(β_ S A).hom ≫ f.left, by
      rw [Category.assoc, Over.w, Category.comp_id]
      exact braiding_hom_snd _ _⟩
  invFun f := Over.homMk ((β_ A S).hom ≫ (sectionSpaceHomEquiv X.hom (𝟙 S) A f).val) (by
    rw [Category.assoc, (sectionSpaceHomEquiv X.hom (𝟙 S) A f).property, Category.comp_id]
    exact braiding_hom_fst _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    change (β_ A S).hom ≫ ((sectionSpaceHomEquiv X.hom (𝟙 S) A)
      ((sectionSpaceHomEquiv X.hom (𝟙 S) A).symm _)).val = f.left
    rw [Equiv.apply_symm_apply]
    simp [← Category.assoc]
  right_inv f := by
    apply (sectionSpaceHomEquiv X.hom (𝟙 S) A).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change (β_ S A).hom ≫ (β_ A S).hom ≫ (sectionSpaceHomEquiv X.hom (𝟙 S) A f).val =
      (sectionSpaceHomEquiv X.hom (𝟙 S) A f).val
    simp [← Category.assoc]

/-- The comparison with the pinned simplicial section space, evaluated on any probe. -/
def sectionSpaceHomComparison (q : K ⟶ (ihom S).obj D) (A : SSet.{u}) :
    (A ⟶ fatUndercategory q) ≃
      (A ⟶ sectionSpace (obj (parameterHomEquiv S K D q)).hom (𝟙 S)) :=
  (sectionHomEquiv q A).trans (overSectionHomEquiv _ A)

theorem sectionSpaceHomComparison_family (q : K ⟶ (ihom S).obj D)
    (a : A ⟶ fatUndercategory q) :
    (sectionSpaceHomEquiv _ (𝟙 S) A (sectionSpaceHomComparison q A a)).val =
      (β_ S A).hom ≫ (sectionHomEquiv q A a).left := by
  change ((sectionSpaceHomEquiv _ (𝟙 S) A) ((sectionSpaceHomEquiv _ (𝟙 S) A).symm _)).val = _
  rw [Equiv.apply_symm_apply]

/-- The extension associated to the section, with its domain presented as
the product of the actual fat join and the parameter. -/
def sectionExtensionFamily (q : K ⟶ (ihom S).obj D) (a : A ⟶ fatUndercategory q) :
    constantShape (fatJoin K A) S ⟶ constantShape D S :=
  (constantFatJoinIso K A S).inv ≫ extend (parameterHomEquiv S K D q) (sectionHomEquiv q A a)

theorem sectionExtensionFamily_eq (q : K ⟶ (ihom S).obj D) (a : A ⟶ fatUndercategory q) :
    sectionExtensionFamily q a =
      parameterHomEquiv S (fatJoin K A) D (fatUndercategoryHomEquiv q A a).val := by
  rw [sectionExtensionFamily, extend_sectionHomEquiv, Iso.inv_hom_id_assoc]

/-- Restricting to any simplicial parameter map restricts the represented
extension by the literal product map. -/
theorem sectionExtensionFamily_restrict (q : K ⟶ (ihom S).obj D)
    (a : A ⟶ fatUndercategory q) (s : T ⟶ S) :
    (sectionExtensionFamily (q ≫ (pre s).app D) (a ≫ fatUndercategoryPostcomp q ((pre s).app D))).left ≫
        D ◁ s = ((fatJoin K A) ◁ s) ≫ (sectionExtensionFamily q a).left := by
  rw [sectionExtensionFamily_eq, sectionExtensionFamily_eq, fatUndercategoryHomEquiv_postcomp,
    parameterHomEquiv_restrict]

/-- At a parameter vertex the product extension gives the actual cone
obtained by evaluation of the ordinary fat-join extension. -/
theorem sectionExtensionFamily_atVertex (q : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory q) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    constantShapeDiagramAtVertex (sectionExtensionFamily q a) s =
      lift (SSet.stdSimplex.isTerminalObj₀.from (fatJoin K Δ[0]) ≫ s) (𝟙 _) ≫
        uncurry (fatUndercategoryHomEquiv q Δ[0] a).val := by
  rw [sectionExtensionFamily_eq, constantShapeDiagramAtVertex, parameterHomEquiv_left_fst, ← Category.assoc]
  congr 1

/-- A probe over a parameter map, with its probe coordinate first. -/
abbrev probeOver (A : SSet.{u}) (s : T ⟶ S) : Over S := Over.mk (snd A T ≫ s)

/-- The literal product restriction of a probe over a parameter map. -/
def probeRestriction (A : SSet.{u}) (s : T ⟶ S) : probeOver A s ⟶ constantShape A S :=
  Over.homMk (A ◁ s) (whiskerLeft_snd _ _)

@[simp]
theorem probeRestriction_left (A : SSet.{u}) (s : T ⟶ S) :
    (probeRestriction A s).left = A ◁ s := by
  rfl

private def restrictedPairsIso (K A : SSet.{u}) (s : T ⟶ S) :
    pairs (constantShape K T) (constantShape A T) ≅ pairs (constantShape K S) (probeOver A s) where
  hom := pullback.lift (first _ _ ≫ K ◁ s) (second _ _) (by
    change (first (constantShape K T) (constantShape A T) ≫ K ◁ s) ≫ snd K S =
      second (constantShape K T) (constantShape A T) ≫ snd A T ≫ s
    rw [Category.assoc, whiskerLeft_snd]
    exact pullback.condition_assoc _)
  inv := pullback.lift (lift (first _ _ ≫ fst K S) (second _ _ ≫ snd A T)) (second _ _) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [first]
      · simpa [first, second] using
          (pullback.condition (f := snd K T) (g := snd A T)).symm
    · simp [second]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [first]
      · simpa [first, second] using
          (pullback.condition (f := snd K S) (g := snd A T ≫ s)).symm
    · simp [second]

@[reassoc]
private theorem restrictedPairsIso_first (K A : SSet.{u}) (s : T ⟶ S) :
    (restrictedPairsIso K A s).hom ≫ first (constantShape K S) (probeOver A s) =
      first (constantShape K T) (constantShape A T) ≫ K ◁ s :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem restrictedPairsIso_second (K A : SSet.{u}) (s : T ⟶ S) :
    (restrictedPairsIso K A s).hom ≫ second (constantShape K S) (probeOver A s) =
      second (constantShape K T) (constantShape A T) :=
  pullback.lift_snd _ _ _

/-- Restrict the left family over the parameter while retaining the actual
probe on the right. -/
def parameterJoinRestriction (K A : SSet.{u}) (s : T ⟶ S) :
    carrier (constantShape K T) (constantShape A T) ⟶ carrier (constantShape K S) (probeOver A s) :=
  desc ((K ◁ s) ≫ inl (constantShape K S) (probeOver A s))
    ((restrictedPairsIso K A s).hom ▷ Δ[1] ≫ middle (constantShape K S) (probeOver A s))
    (inr (constantShape K S) (probeOver A s))
    (by rw [SSet.ι₀_comp_assoc, ι₀_middle, restrictedPairsIso_first_assoc])
    (by rw [SSet.ι₁_comp_assoc, ι₁_middle, restrictedPairsIso_second_assoc])

@[reassoc]
theorem inl_parameterJoinRestriction (K A : SSet.{u}) (s : T ⟶ S) :
    inl (constantShape K T) (constantShape A T) ≫ parameterJoinRestriction K A s =
      (K ◁ s) ≫ inl (constantShape K S) (probeOver A s) := by
  rw [parameterJoinRestriction, inl_desc]

@[reassoc]
theorem inr_parameterJoinRestriction (K A : SSet.{u}) (s : T ⟶ S) :
    inr (constantShape K T) (constantShape A T) ≫ parameterJoinRestriction K A s =
      inr (constantShape K S) (probeOver A s) := by
  rw [parameterJoinRestriction, inr_desc]

@[reassoc]
private theorem middle_parameterJoinRestriction (K A : SSet.{u}) (s : T ⟶ S) :
    middle (constantShape K T) (constantShape A T) ≫ parameterJoinRestriction K A s =
      (restrictedPairsIso K A s).hom ▷ Δ[1] ≫ middle (constantShape K S) (probeOver A s) := by
  rw [parameterJoinRestriction, middle_desc]

private theorem parameterHomEquiv_restrict_fst (q : A ⟶ (ihom S).obj D) (s : T ⟶ S) :
    (parameterHomEquiv T A D (q ≫ (pre s).app D)).left ≫ fst D T =
      (A ◁ s) ≫ (parameterHomEquiv S A D q).left ≫ fst D S := by
  have h := congrArg (· ≫ fst D S) (parameterHomEquiv_restrict q s)
  simpa only [Category.assoc, whiskerLeft_fst] using h

private def productTargetHomEquiv (X : Over S) (D : SSet.{u}) :
    (X ⟶ constantShape D S) ≃ (X.left ⟶ D) where
  toFun f := f.left ≫ fst D S
  invFun f := Over.homMk (lift f X.hom) (lift_snd _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · exact lift_fst _ _
    · exact (lift_snd _ _).trans (Over.w f).symm
  right_inv f := lift_fst _ _

private def restrictionExtensionRawEquiv (K A : SSet.{u}) (s : T ⟶ S)
    (q : (constantShape K S).left ⟶ D) :
    {d : carrier (constantShape K S) (probeOver A s) ⟶ D //
      inl (constantShape K S) (probeOver A s) ≫ d = q} ≃
    {d : carrier (constantShape K T) (constantShape A T) ⟶ D //
      inl (constantShape K T) (constantShape A T) ≫ d = (K ◁ s) ≫ q} where
  toFun d := ⟨parameterJoinRestriction K A s ≫ d.val, by rw [inl_parameterJoinRestriction_assoc, d.property]⟩
  invFun d := ⟨desc q
    ((restrictedPairsIso K A s).inv ▷ Δ[1] ≫ middle (constantShape K T) (constantShape A T) ≫ d.val)
    (inr (constantShape K T) (constantShape A T) ≫ d.val)
    (by
      apply (cancel_epi (restrictedPairsIso K A s).hom).1
      simp only [SSet.ι₀_comp_assoc, ι₀_middle_assoc, d.property,
        restrictedPairsIso_first_assoc, Iso.hom_inv_id_assoc])
    (by
      apply (cancel_epi (restrictedPairsIso K A s).hom).1
      simp only [SSet.ι₁_comp_assoc, ι₁_middle_assoc, restrictedPairsIso_second_assoc,
        Iso.hom_inv_id_assoc]), by rw [inl_desc]⟩
  left_inv d := by
    apply Subtype.ext
    apply RelativeFatJoin.hom_ext
    · rw [inl_desc, d.property]
    · rw [middle_desc, middle_parameterJoinRestriction_assoc, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    · rw [inr_desc, inr_parameterJoinRestriction_assoc]
  right_inv d := by
    apply Subtype.ext
    apply RelativeFatJoin.hom_ext
    · rw [inl_parameterJoinRestriction_assoc, inl_desc, d.property]
    · rw [middle_parameterJoinRestriction_assoc, middle_desc, ← comp_whiskerRight_assoc,
        Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    · rw [inr_parameterJoinRestriction_assoc, inr_desc]

private def productExtensionEquiv (X : Over S) (Z : Over S)
    (i : X ⟶ Z) (q : X ⟶ constantShape D S) :
    { d : Z ⟶ constantShape D S // i ≫ d = q } ≃
      { d : Z.left ⟶ D // i.left ≫ d = q.left ≫ fst D S } :=
  (productTargetHomEquiv Z D).subtypeEquiv (fun d ↦ by
    change (i ≫ d = q) ↔ i.left ≫ d.left ≫ fst D S = q.left ≫ fst D S
    rw [← Category.assoc]
    exact ((productTargetHomEquiv X D).apply_eq_iff_eq).symm)

private def restrictionExtensionEquiv (q : K ⟶ (ihom S).obj D) (A : SSet.{u}) (s : T ⟶ S) :
    { d : RelativeFatJoin.obj (constantShape K S) (probeOver A s) ⟶ constantShape D S //
      inlOver _ _ ≫ d = parameterHomEquiv S K D q } ≃
    { d : RelativeFatJoin.obj (constantShape K T) (constantShape A T) ⟶ constantShape D T //
      inlOver _ _ ≫ d = parameterHomEquiv T K D (q ≫ (pre s).app D) } :=
  (productExtensionEquiv _ _ (inlOver (constantShape K S) (probeOver A s))
      (parameterHomEquiv S K D q)).trans
    ((restrictionExtensionRawEquiv K A s ((parameterHomEquiv S K D q).left ≫ fst D S)).trans
      ((Equiv.subtypeEquivProp (by
        funext d
        change (_ = (K ◁ s) ≫ (parameterHomEquiv S K D q).left ≫ fst D S) =
          (_ = (parameterHomEquiv T K D (q ≫ (pre s).app D)).left ≫ fst D T)
        rw [parameterHomEquiv_restrict_fst, inlOver_left])).trans
      (productExtensionEquiv _ _ (inlOver (constantShape K T) (constantShape A T))
        (parameterHomEquiv T K D (q ≫ (pre s).app D))).symm))

private theorem restrictionExtensionEquiv_fst (q : K ⟶ (ihom S).obj D) (s : T ⟶ S)
    (d : RelativeFatJoin.obj (constantShape K S) (probeOver A s) ⟶ constantShape D S)
    (hd : inlOver _ _ ≫ d = parameterHomEquiv S K D q) :
    ((restrictionExtensionEquiv q A s ⟨d, hd⟩).val).left ≫ fst D T =
      parameterJoinRestriction K A s ≫ d.left ≫ fst D S :=
  lift_fst _ _

/-- Probes into the fat undercategory for the restricted parameter are
families of sections into the original parametrized fat undercategory. -/
def sectionHomEquivOver (q : K ⟶ (ihom S).obj D) (s : T ⟶ S) (A : SSet.{u}) :
    (A ⟶ fatUndercategory (q ≫ (pre s).app D)) ≃
      (probeOver A s ⟶ obj (parameterHomEquiv S K D q)) :=
  let r := parameterHomEquiv T K D (q ≫ (pre s).app D)
  (sectionHomEquiv (q ≫ (pre s).app D) A).trans
    ((homEquiv r (constantShape A T)).trans
      ((restrictionExtensionEquiv q A s).symm.trans
        (homEquiv (parameterHomEquiv S K D q) (probeOver A s)).symm))

/-- The parameter comparison is computed on the represented extensions. -/
theorem extend_sectionHomEquivOver (q : K ⟶ (ihom S).obj D) (s : T ⟶ S)
    (a : A ⟶ fatUndercategory (q ≫ (pre s).app D)) :
    parameterJoinRestriction K A s ≫
      (extend (parameterHomEquiv S K D q) (sectionHomEquivOver q s A a)).left ≫ fst D S =
        (extend (parameterHomEquiv T K D (q ≫ (pre s).app D))
          (sectionHomEquiv (q ≫ (pre s).app D) A a)).left ≫ fst D T := by
  let r := parameterHomEquiv S K D q
  let r' := parameterHomEquiv T K D (q ≫ (pre s).app D)
  let e := restrictionExtensionEquiv q A s
  let x := homEquiv r' (constantShape A T) (sectionHomEquiv (q ≫ (pre s).app D) A a)
  have h : (homEquiv r (probeOver A s) (sectionHomEquivOver q s A a)) = e.symm x := by
    change (homEquiv r (probeOver A s)) ((homEquiv r (probeOver A s)).symm (e.symm x)) = _
    rw [Equiv.apply_symm_apply]
  have w := restrictionExtensionEquiv_fst q s
    ((homEquiv r (probeOver A s) (sectionHomEquivOver q s A a)).val)
    ((homEquiv r (probeOver A s) (sectionHomEquivOver q s A a)).property)
  rw [h, Equiv.apply_symm_apply, ← h] at w
  simpa only [x, r, r', homEquiv_apply_val] using w.symm

@[reassoc]
private theorem parameterJoinRestriction_mapRight (K A : SSet.{u}) (s : T ⟶ S) :
    parameterJoinRestriction K A s ≫
        (mapRight (constantShape K S) (probeOver A s) (probeRestriction A s)).left ≫
          (constantFatJoinIso K A S).hom.left =
      (constantFatJoinIso K A T).hom.left ≫ (fatJoin K A ◁ s) := by
  have hl (U : SSet.{u}) :
      inl (constantShape K U) (constantShape A U) ≫ (constantFatJoinIso K A U).hom.left =
        fatJoinInl K A ▷ U := by
    simpa only [Over.comp_left, inlOver_left, constantShapeMap_left] using
      congrArg (·.left) (inl_constantFatJoinIso_hom K A U)
  have hr (U : SSet.{u}) :
      inr (constantShape K U) (constantShape A U) ≫ (constantFatJoinIso K A U).hom.left =
        fatJoinInr K A ▷ U := by
    simpa only [Over.comp_left, inrOver_left, constantShapeMap_left] using
      congrArg (·.left) (inr_constantFatJoinIso_hom K A U)
  have hm (U : SSet.{u}) :
      middle (constantShape K U) (constantShape A U) ≫ (constantFatJoinIso K A U).hom.left =
        (cylinderProductIso K A U).hom ≫ fatJoinCylinder K A ▷ U := by
    change middle _ _ ≫ (constantFatJoinHom K A U).left = _
    simpa only [Over.comp_left, middleOver_left, constantShapeMap_left, cylinderOverToProduct,
      Over.homMk_left] using congrArg (·.left) (middle_constantFatJoinHom K A U)
  apply RelativeFatJoin.hom_ext
  · have w := congrArg (·.left) (inlOver_mapRight (constantShape K S) (probeOver A s) (probeRestriction A s))
    simp only [Over.comp_left, inlOver_left] at w
    rw [inl_parameterJoinRestriction_assoc, ← Category.assoc _ ((mapRight _ _ _).left),
      w, hl, ← Category.assoc, hl, whisker_exchange]
  · have w := congrArg (·.left) (middleOver_mapRight (constantShape K S) (probeOver A s) (probeRestriction A s))
    simp only [Over.comp_left, middleOver_left, cylinderMapRight_left] at w
    rw [middle_parameterJoinRestriction_assoc, ← Category.assoc _ ((mapRight _ _ _).left),
      w, Category.assoc, hm, ← Category.assoc (middle _ _), hm,
      Category.assoc (cylinderProductIso K A T).hom, ← whisker_exchange,
      ← Category.assoc (cylinderProductIso K A T).hom, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [cylinderProductIso, swapMiddleIso, pairOverIso, pairCoordinates, restrictedPairsIso_first_assoc]
        · simp [cylinderProductIso, swapMiddleIso, pairOverIso, pairCoordinates, probeRestriction,
            restrictedPairsIso_second_assoc]
      · simp [cylinderProductIso, swapMiddleIso]
    · simp [cylinderProductIso, swapMiddleIso, pairOverIso, restrictedPairsIso_first_assoc]
  · have w := congrArg (·.left) (inrOver_mapRight (constantShape K S) (probeOver A s) (probeRestriction A s))
    simp only [Over.comp_left, inrOver_left] at w
    rw [inr_parameterJoinRestriction_assoc, ← Category.assoc, w, Category.assoc, hr, ← Category.assoc, hr]
    exact whisker_exchange _ _

private theorem sectionHomOver_ext (q : K ⟶ (ihom S).obj D) (s : T ⟶ S)
    {a b : probeOver A s ⟶ obj (parameterHomEquiv S K D q)}
    (h : parameterJoinRestriction K A s ≫ (extend (parameterHomEquiv S K D q) a).left ≫ fst D S =
      parameterJoinRestriction K A s ≫ (extend (parameterHomEquiv S K D q) b).left ≫ fst D S) :
    a = b := by
  let r := parameterHomEquiv S K D q
  let e := restrictionExtensionEquiv q A s
  apply (homEquiv r (probeOver A s)).injective
  apply e.injective
  apply Subtype.ext
  apply (productTargetHomEquiv _ D).injective
  change ((e _).val).left ≫ fst D T = ((e _).val).left ≫ fst D T
  rw [restrictionExtensionEquiv_fst, restrictionExtensionEquiv_fst]
  simpa only [r, homEquiv_apply_val] using h

/-- Restricted probes are literally obtained by precomposing the original
section family with the product of the parameter map and the identity on the probe. -/
theorem sectionHomEquivOver_restrict (q : K ⟶ (ihom S).obj D) (s : T ⟶ S)
    (a : A ⟶ fatUndercategory q) :
    sectionHomEquivOver q s A (a ≫ fatUndercategoryPostcomp q ((pre s).app D)) =
      probeRestriction A s ≫ sectionHomEquiv q A a := by
  apply sectionHomOver_ext q s
  rw [extend_sectionHomEquivOver, extend_naturality, extend_sectionHomEquiv, extend_sectionHomEquiv]
  simp only [Over.comp_left, Category.assoc]
  rw [parameterJoinRestriction_mapRight_assoc, fatUndercategoryHomEquiv_postcomp,
    parameterHomEquiv_restrict_fst]

/-- The map on a probe over a parameter map, induced by a map of probe coordinates. -/
def probeMap (s : T ⟶ S) (f : A ⟶ B) : probeOver A s ⟶ probeOver B s :=
  Over.homMk (f ▷ T) (whiskerRight_snd_assoc _ _ _)

@[simp]
theorem probeMap_left (s : T ⟶ S) (f : A ⟶ B) : (probeMap s f).left = f ▷ T := by
  rfl

private theorem restrictedPairsIso_naturality (K : SSet.{u}) (s : T ⟶ S) (f : A ⟶ B) :
    (restrictedPairsIso K A s).hom ≫
        pairsMapRight (constantShape K S) (probeOver A s) (probeMap s f) =
      pairsMapRight (constantShape K T) (constantShape A T) (constantShapeMap T f) ≫
        (restrictedPairsIso K B s).hom := by
  apply pullback.hom_ext
  · change _ ≫ first (constantShape K S) (probeOver B s) = _ ≫ first (constantShape K S) (probeOver B s)
    simp [Category.assoc, restrictedPairsIso_first]
  · change _ ≫ second (constantShape K S) (probeOver B s) = _ ≫ second (constantShape K S) (probeOver B s)
    simp [Category.assoc, restrictedPairsIso_second, restrictedPairsIso_second_assoc]

@[reassoc]
private theorem parameterJoinRestriction_naturality (K : SSet.{u}) (s : T ⟶ S) (f : A ⟶ B) :
    parameterJoinRestriction K A s ≫ (mapRight (constantShape K S) (probeOver A s) (probeMap s f)).left =
      (mapRight (constantShape K T) (constantShape A T) (constantShapeMap T f)).left ≫
        parameterJoinRestriction K B s := by
  have left {U : SSet.{u}} {X Y Z : Over U} (g : Y ⟶ Z) :
      inl X Y ≫ (mapRight X Y g).left = inl X Z :=
    congrArg (·.left) (inlOver_mapRight X Y g)
  have middleMap {U : SSet.{u}} {X Y Z : Over U} (g : Y ⟶ Z) :
      middle X Y ≫ (mapRight X Y g).left = (pairsMapRight X Y g ▷ Δ[1]) ≫ middle X Z := by
    simpa only [Over.comp_left, middleOver_left, cylinderMapRight_left] using
      congrArg (·.left) (middleOver_mapRight X Y g)
  have right {U : SSet.{u}} {X Y Z : Over U} (g : Y ⟶ Z) :
      inr X Y ≫ (mapRight X Y g).left = g.left ≫ inr X Z :=
    congrArg (·.left) (inrOver_mapRight X Y g)
  apply RelativeFatJoin.hom_ext
  · rw [inl_parameterJoinRestriction_assoc, left, ← Category.assoc (inl _ _),
      left, inl_parameterJoinRestriction]
  · rw [middle_parameterJoinRestriction_assoc, middleMap,
      ← Category.assoc (middle _ _), middleMap, Category.assoc,
      middle_parameterJoinRestriction, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      restrictedPairsIso_naturality]
  · rw [inr_parameterJoinRestriction_assoc, right, ← Category.assoc, right, Category.assoc,
      inr_parameterJoinRestriction, probeMap_left, constantShapeMap_left]

/-- Precomposition on an arbitrary probe commutes with the comparison over
a parameter map. -/
theorem sectionHomEquivOver_precomp (q : K ⟶ (ihom S).obj D) (s : T ⟶ S)
    (f : A ⟶ B) (a : B ⟶ fatUndercategory (q ≫ (pre s).app D)) :
    sectionHomEquivOver q s A (f ≫ a) = probeMap s f ≫ sectionHomEquivOver q s B a := by
  apply sectionHomOver_ext q s
  rw [extend_sectionHomEquivOver, sectionHomEquiv_precomp, extend_naturality, extend_naturality]
  simp only [Over.comp_left, Category.assoc]
  rw [parameterJoinRestriction_naturality_assoc, extend_sectionHomEquivOver]

/-- Restricting parameters commutes with postcomposing in the target. -/
theorem parameterPostcomp_restrict (q : K ⟶ (ihom S).obj D) (s : T ⟶ S) (p : D ⟶ E) :
    (q ≫ (pre s).app D) ≫ (ihom T).map p = (q ≫ (ihom S).map p) ≫ (pre s).app E := by
  rw [Category.assoc, ← (pre s).naturality p, Category.assoc]

/-- Target postcomposition on the restricted fat undercategory gives the
same map over the original base as postcomposition of the parametrized slice. -/
theorem sectionHomEquivOver_postcomp (q : K ⟶ (ihom S).obj D) (s : T ⟶ S) (p : D ⟶ E)
    (a : A ⟶ fatUndercategory (q ≫ (pre s).app D)) :
    sectionHomEquivOver (q ≫ (ihom S).map p) s A
      (a ≫ fatUndercategoryChange (q ≫ (pre s).app D) (𝟙 K) ((ihom T).map p)
        ((Category.id_comp _).trans (parameterPostcomp_restrict q s p))) =
      sectionHomEquivOver q s A a ≫ postcomp (parameterHomEquiv S K D q) (constantShapeMap S p) ≫
        eqToHom (congrArg obj (parameterHomEquiv_postcomp q p).symm) := by
  apply sectionHomOver_ext (q ≫ (ihom S).map p) s
  rw [extend_sectionHomEquivOver, ← Category.assoc (sectionHomEquivOver q s A a),
    extend_eqToHom, extend_postcomp, extend_sectionHomEquiv]
  simp only [Over.comp_left, constantShapeMap_left, Category.assoc, whiskerRight_fst]
  rw [fatUndercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp, parameterHomEquiv_postcomp]
  simp only [Over.comp_left, constantShapeMap_left, Category.assoc, whiskerRight_fst]
  have h := congrArg (· ≫ p) (extend_sectionHomEquivOver q s a)
  rw [extend_sectionHomEquiv] at h
  simpa only [Over.comp_left, Category.assoc] using h.symm
  exact (parameterHomEquiv_postcomp q p).symm

end

end HigherToposTheory.ParametrizedFatUndercategory
