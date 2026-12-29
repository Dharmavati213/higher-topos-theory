module

public import HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition

import all HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Relative fat undercategories of diagrams of sections

An arbitrary simplicial diagram in a strict section space gives a constant-shape
diagram over the base. Its fat undercategory represents sections of the relative
fat undercategory. The identification respects the entire cone family and its
free endpoint.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

noncomputable section

variable {S K A B : SSet.{u}}

/-- Transposing into the slice commutes with a change of simplicial parameter. -/
theorem overSectionHomEquiv_symm_precomp (Y : Over S) (i : A ⟶ B)
    (f : B ⟶ sectionSpace Y.hom (𝟙 S)) :
    (overSectionHomEquiv Y A).symm (i ≫ f) =
      constantShapeMap S i ≫ (overSectionHomEquiv Y B).symm f := by
  apply Over.OverMorphism.ext
  have swap : (β_ A S).hom ≫ (S ◁ i) = (i ▷ S) ≫ (β_ B S).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  change (β_ A S).hom ≫ (sectionSpaceHomEquiv Y.hom (𝟙 S) A (i ≫ f)).val =
    (i ▷ S) ≫ (β_ B S).hom ≫ (sectionSpaceHomEquiv Y.hom (𝟙 S) B f).val
  rw [sectionSpaceHomEquiv_comp_parameter, ← Category.assoc, swap, Category.assoc]

/-- Transposing into the slice commutes with postcomposition over the base. -/
theorem overSectionHomEquiv_symm_postcomp {X Z : Over S} (f : X ⟶ Z)
    (b : A ⟶ sectionSpace X.hom (𝟙 S)) :
    (overSectionHomEquiv Z A).symm
        (b ≫ sectionSpacePostcompose X.hom Z.hom f.left (Over.w f) (𝟙 S)) =
      (overSectionHomEquiv X A).symm b ≫ f := by
  apply Over.OverMorphism.ext
  change (β_ A S).hom ≫ (sectionSpaceHomEquiv Z.hom (𝟙 S) A
    (b ≫ sectionSpacePostcompose X.hom Z.hom f.left (Over.w f) (𝟙 S))).val =
    ((β_ A S).hom ≫ (sectionSpaceHomEquiv X.hom (𝟙 S) A b).val) ≫ f.left
  rw [sectionSpaceHomEquiv_comp_postcompose, Category.assoc]

variable (X : Over S)

private abbrev relativeDiagram (p : K ⟶ sectionSpace X.hom (𝟙 S)) := (overSectionHomEquiv X K).symm p

private def relativeConeExtensionEquiv (p : K ⟶ sectionSpace X.hom (𝟙 S)) (A : SSet.{u}) :
    {f : fatJoin K A ⟶ sectionSpace X.hom (𝟙 S) // fatJoinInl K A ≫ f = p} ≃
      {d : RelativeFatJoin.obj (constantShape K S) (constantShape A S) ⟶ X //
        RelativeFatJoin.inlOver _ _ ≫ d = relativeDiagram X p} :=
  ((overSectionHomEquiv X (fatJoin K A)).symm.trans
    ((constantFatJoinIso K A S).symm.homCongr (Iso.refl X))).subtypeEquiv fun f ↦ by
      change _ ↔ RelativeFatJoin.inlOver _ _ ≫
        (constantFatJoinIso K A S).hom ≫ (overSectionHomEquiv X _).symm f ≫ 𝟙 _ = relativeDiagram X p
      rw [Category.comp_id, inl_constantFatJoinIso_hom_assoc, ← overSectionHomEquiv_symm_precomp,
        (overSectionHomEquiv X K).symm.apply_eq_iff_eq]

/-- An arbitrary fat cone family transposes to a slice map into the relative undercategory. -/
def relativeConeHomEquiv (p : K ⟶ sectionSpace X.hom (𝟙 S)) (A : SSet.{u}) :
    (A ⟶ fatUndercategory p) ≃ (constantShape A S ⟶ obj ((overSectionHomEquiv X K).symm p)) :=
  (fatUndercategoryHomEquiv p A).trans ((relativeConeExtensionEquiv X p A).trans (homEquiv _ _).symm)

/-- The transposed family extends by the constant-shape fat-join isomorphism. -/
theorem extend_relativeConeHomEquiv (p : K ⟶ sectionSpace X.hom (𝟙 S)) (a : A ⟶ fatUndercategory p) :
    extend ((overSectionHomEquiv X K).symm p) (relativeConeHomEquiv X p A a) =
      (constantFatJoinIso K A S).hom ≫ (overSectionHomEquiv X _).symm (fatUndercategoryHomEquiv p A a).val := by
  rw [← homEquiv_apply_val]
  change ((homEquiv (relativeDiagram X p) (constantShape A S)) ((homEquiv (relativeDiagram X p) (constantShape A S)).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  exact Category.comp_id ((constantFatJoinIso K A S).hom ≫
    (overSectionHomEquiv X _).symm (fatUndercategoryHomEquiv p A a).val)

private theorem relativeConeHomEquiv_precomp (p : K ⟶ sectionSpace X.hom (𝟙 S)) (i : A ⟶ B)
    (a : B ⟶ fatUndercategory p) :
    relativeConeHomEquiv X p A (i ≫ a) = constantShapeMap S i ≫ relativeConeHomEquiv X p B a := by
  apply (homEquiv (relativeDiagram X p) (constantShape A S)).injective
  apply Subtype.ext
  rw [homEquiv_apply_val, homEquiv_apply_val, extend_relativeConeHomEquiv, extend_naturality,
    extend_relativeConeHomEquiv, constantFatJoinIso_naturality_assoc,
    fatUndercategoryHomEquiv_naturality]
  exact congrArg ((constantFatJoinIso K A S).hom ≫ ·) (overSectionHomEquiv_symm_precomp _ _ _)

private def sectionComparison (p : K ⟶ sectionSpace X.hom (𝟙 S)) (A : SSet.{u}) :
    (A ⟶ fatUndercategory p) ≃ (A ⟶ sectionSpace (obj ((overSectionHomEquiv X K).symm p)).hom (𝟙 S)) :=
  (relativeConeHomEquiv X p A).trans (overSectionHomEquiv _ A)

private theorem sectionComparison_precomp (p : K ⟶ sectionSpace X.hom (𝟙 S)) (i : A ⟶ B)
    (a : B ⟶ fatUndercategory p) :
    sectionComparison X p A (i ≫ a) = i ≫ sectionComparison X p B a := by
  apply (overSectionHomEquiv _ _).symm.injective
  change (overSectionHomEquiv _ _).symm
    (overSectionHomEquiv _ _ (relativeConeHomEquiv X p _ (i ≫ a))) =
      (overSectionHomEquiv _ _).symm
        (i ≫ overSectionHomEquiv _ _ (relativeConeHomEquiv X p _ a))
  rw [overSectionHomEquiv_symm_precomp, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    relativeConeHomEquiv_precomp]

/-- The fat undercategory of the original diagram in the section space
represents sections of its relative fat undercategory. -/
def relativeSectionFatUndercategoryIso (p : K ⟶ sectionSpace X.hom (𝟙 S)) :
    fatUndercategory p ≅ sectionSpace
      (obj ((overSectionHomEquiv X K).symm p)).hom (𝟙 S) where
  hom := sectionComparison X p _ (𝟙 _)
  inv := (sectionComparison X p _).symm (𝟙 _)
  hom_inv_id := by
    apply (sectionComparison X p _).injective
    rw [sectionComparison_precomp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← sectionComparison_precomp, Category.comp_id, Equiv.apply_symm_apply]

private theorem relativeSectionFatUndercategoryIso_comp (p : K ⟶ sectionSpace X.hom (𝟙 S))
    (a : A ⟶ fatUndercategory p) :
    a ≫ (relativeSectionFatUndercategoryIso X p).hom = sectionComparison X p A a := by
  change a ≫ sectionComparison X p _ (𝟙 _) = _
  rw [← sectionComparison_precomp, Category.comp_id]

/-- On each simplicial parameter the isomorphism is the transpose of the slice map. -/
theorem relativeSectionFatUndercategoryIso_hom_apply (p : K ⟶ sectionSpace X.hom (𝟙 S))
    (a : A ⟶ fatUndercategory p) :
    a ≫ (relativeSectionFatUndercategoryIso X p).hom =
      overSectionHomEquiv _ A (relativeConeHomEquiv X p A a) :=
  relativeSectionFatUndercategoryIso_comp X p a

/-- The section comparison transposes the original extension on every simplicial parameter. -/
theorem relativeSectionFatUndercategoryIso_family (p : K ⟶ sectionSpace X.hom (𝟙 S))
    (a : A ⟶ fatUndercategory p) :
    extend ((overSectionHomEquiv X K).symm p)
      ((overSectionHomEquiv _ A).symm (a ≫ (relativeSectionFatUndercategoryIso X p).hom)) =
      (constantFatJoinIso K A S).hom ≫
        (overSectionHomEquiv X (fatJoin K A)).symm (fatUndercategoryHomEquiv p A a).val := by
  rw [relativeSectionFatUndercategoryIso_comp]
  change extend (relativeDiagram X p)
    ((overSectionHomEquiv _ A).symm (overSectionHomEquiv _ A (relativeConeHomEquiv X p A a))) = _
  rw [Equiv.symm_apply_apply, extend_relativeConeHomEquiv]

/-- The apex of the original fat cone is the image of its relative section
under the free-endpoint projection. -/
theorem relativeSectionFatUndercategoryIso_apex (p : K ⟶ sectionSpace X.hom (𝟙 S))
    (a : A ⟶ fatUndercategory p) :
    (overSectionHomEquiv _ A).symm (a ≫ (relativeSectionFatUndercategoryIso X p).hom) ≫
        projection ((overSectionHomEquiv X K).symm p) =
      (overSectionHomEquiv X A).symm (a ≫ fatUndercategoryProjection p) := by
  rw [← inr_extend, relativeSectionFatUndercategoryIso_family, inr_constantFatJoinIso_hom_assoc,
    fatUndercategoryProjection_homEquiv, overSectionHomEquiv_symm_precomp]


/-- Postcomposition with the free-endpoint projection agrees with the ordinary
fat-undercategory projection. -/
@[reassoc]
theorem relativeSectionFatUndercategoryIso_projection (p : K ⟶ sectionSpace X.hom (𝟙 S)) :
    (relativeSectionFatUndercategoryIso X p).hom ≫ sectionSpacePostcompose _ _
      (projection ((overSectionHomEquiv X K).symm p)).left (Over.w _) (𝟙 S) =
      fatUndercategoryProjection p := by
  apply (overSectionHomEquiv X _).symm.injective
  rw [overSectionHomEquiv_symm_postcomp]
  simpa only [Category.id_comp] using relativeSectionFatUndercategoryIso_apex X p
    (𝟙 (fatUndercategory p))

end

end HigherToposTheory.ParametrizedFatUndercategory
