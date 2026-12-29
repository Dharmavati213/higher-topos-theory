module

public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.RelativeSectionFatUndercategory

import all HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality

/-!
# Functors as sections of a product projection

The exponential represents sections of the literal projection `D × S → S`.
Over a vertex of `S`, its evaluation in the strict pullback followed by
forgetting the base coordinate is ordinary exponential evaluation.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv)
open scoped Simplicial

universe u

namespace HigherToposTheory

open ParametrizedFatUndercategory

noncomputable section

variable {K A B S D : SSet.{u}}

private def productSectionHomEquiv (S D A : SSet.{u}) :
    (A ⟶ (ihom S).obj D) ≃ (A ⟶ sectionSpace (snd D S) (𝟙 S)) :=
  (parameterHomEquiv S A D).trans (overSectionHomEquiv (constantShape D S) A)

private theorem productSectionHomEquiv_precomp (i : A ⟶ B) (f : B ⟶ (ihom S).obj D) :
    productSectionHomEquiv S D A (i ≫ f) = i ≫ productSectionHomEquiv S D B f := by
  apply (overSectionHomEquiv (constantShape D S) A).symm.injective
  change (overSectionHomEquiv (constantShape D S) A).symm
    (overSectionHomEquiv _ _ (parameterHomEquiv S A D (i ≫ f))) =
      (overSectionHomEquiv (constantShape D S) A).symm
        (i ≫ overSectionHomEquiv _ _ (parameterHomEquiv S B D f))
  rw [overSectionHomEquiv_symm_precomp, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    parameterHomEquiv_precomp]

/-- A functor is a strict section of the second product projection. -/
def functorProductSectionIso (S D : SSet.{u}) :
    (ihom S).obj D ≅ sectionSpace (snd D S) (𝟙 S) where
  hom := productSectionHomEquiv S D _ (𝟙 _)
  inv := (productSectionHomEquiv S D _).symm (𝟙 _)
  hom_inv_id := by
    apply (productSectionHomEquiv S D _).injective
    rw [productSectionHomEquiv_precomp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← productSectionHomEquiv_precomp, Category.comp_id, Equiv.apply_symm_apply]

/-- The comparison sends any diagram or cone to its transposed diagram over
the base. The same formula applies after restriction of the simplicial parameter. -/
theorem functorProductSectionIso_sliceDiagram (f : A ⟶ (ihom S).obj D) :
    (overSectionHomEquiv (constantShape D S) A).symm (f ≫ (functorProductSectionIso S D).hom) =
      parameterHomEquiv S A D f := by
  change (overSectionHomEquiv (constantShape D S) A).symm
    (f ≫ productSectionHomEquiv S D _ (𝟙 _)) = _
  rw [← productSectionHomEquiv_precomp, Category.comp_id]
  exact Equiv.symm_apply_apply (overSectionHomEquiv (constantShape D S) A) _

/-- Evaluation in the literal strict fiber of the product projection agrees
with ordinary functor evaluation under the canonical strict-fiber isomorphism. -/
@[reassoc]
theorem functorProductSectionIso_evaluation (s : S _⦋0⦌) :
    (functorProductSectionIso S D).hom ≫ strictFiberSectionEvaluation (snd D S) s ≫
        (constantShapeVertexIso D (SSet.const s)).hom =
      evalAtVertex s D := by
  let A := (ihom S).obj D
  let f := (functorProductSectionIso S D).hom
  have hf := functorProductSectionIso_sliceDiagram (𝟙 A)
  rw [Category.id_comp] at hf
  have h := congrArg (fun a : constantShape A S ⟶ constantShape D S ↦ a.left ≫ fst D S) hf
  change ((β_ A S).hom ≫ (sectionSpaceHomEquiv (snd D S) (𝟙 S) A f).val) ≫ fst D S =
    (parameterHomEquiv S A D (𝟙 A)).left ≫ fst D S at h
  rw [Category.assoc, parameterHomEquiv_left_fst] at h
  have h' := congrArg (lift (SSet.const s) (𝟙 A) ≫ (β_ A S).inv ≫ ·) h
  simp only [Iso.inv_hom_id_assoc] at h'
  change f ≫ strictFiberSectionEvaluation (snd D S) s ≫
    pullback.fst (snd D S) (SSet.const s) ≫ fst D S = _
  rw [reassoc_of% comp_strictFiberSectionEvaluation_fst, ← Category.id_comp
    (evalAtVertex s D), comp_evalAtVertex]
  exact h'

/-- Restricting a diagram or cone before the product-section comparison
transposes to precomposition with the corresponding map of product families. -/
theorem functorProductSectionIso_restrict (i : B ⟶ A) (f : A ⟶ (ihom S).obj D) :
    (overSectionHomEquiv (constantShape D S) B).symm ((i ≫ f) ≫ (functorProductSectionIso S D).hom) =
      constantShapeMap S i ≫ parameterHomEquiv S A D f := by
  rw [functorProductSectionIso_sliceDiagram, parameterHomEquiv_precomp]

/-- Evaluating the apex of a cone in the strict product fiber and then
forgetting the base coordinate gives the original evaluated apex. -/
theorem functorProductSectionIso_eval_apex (s : S _⦋0⦌)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom S).obj D) :
    simplicialJoinInr K Δ[0] ≫ (c ≫ (functorProductSectionIso S D).hom) ≫
        strictFiberSectionEvaluation (snd D S) s ≫
        (constantShapeVertexIso D (SSet.const s)).hom =
      simplicialJoinInr K Δ[0] ≫ c ≫ evalAtVertex s D := by
  rw [Category.assoc, functorProductSectionIso_evaluation]

private def functorProductSectionFatUndercategoryIso (q : K ⟶ (ihom S).obj D) :
    fatUndercategory q ≅ fatUndercategory (q ≫ (functorProductSectionIso S D).hom) :=
  fatUndercategoryIsoOfDiagramIso q (Iso.refl K) (functorProductSectionIso S D) (Category.id_comp _)

/-- The fat undercategory of a diagram in a functor simplicial set represents
sections of the corresponding parametrized fat undercategory. -/
def functorFatUndercategorySectionIso (q : K ⟶ (ihom S).obj D) :
    fatUndercategory q ≅ sectionSpace (obj (parameterHomEquiv S K D q)).hom (𝟙 S) :=
  functorProductSectionFatUndercategoryIso q ≪≫
    relativeSectionFatUndercategoryIso (constantShape D S) (q ≫ (functorProductSectionIso S D).hom) ≪≫
    eqToIso (congrArg (fun d : constantShape K S ⟶ constantShape D S ↦
      sectionSpace (obj d).hom (𝟙 S)) (functorProductSectionIso_sliceDiagram q))

private theorem functorRelativeSection_family (q : K ⟶ (ihom S).obj D)
    (r : constantShape K S ⟶ constantShape D S)
    (h : (overSectionHomEquiv (constantShape D S) K).symm
      (q ≫ (functorProductSectionIso S D).hom) = r) (a : A ⟶ fatUndercategory q) :
    extend r ((overSectionHomEquiv _ A).symm
      (a ≫ (functorProductSectionFatUndercategoryIso q).hom ≫
        (relativeSectionFatUndercategoryIso (constantShape D S) (q ≫ (functorProductSectionIso S D).hom)).hom ≫
        eqToHom (congrArg (fun d : constantShape K S ⟶ constantShape D S ↦
          sectionSpace (obj d).hom (𝟙 S)) h))) =
      (constantFatJoinIso K A S).hom ≫ parameterHomEquiv S (fatJoin K A) D
        (fatUndercategoryHomEquiv q A a).val := by
  subst r
  simp only [eqToHom_refl, Category.comp_id]
  rw [← Category.assoc, relativeSectionFatUndercategoryIso_family]
  change _ ≫ (overSectionHomEquiv (constantShape D S) (fatJoin K A)).symm
    (fatUndercategoryHomEquiv _ A
      (a ≫ fatUndercategoryChange q (𝟙 K) (functorProductSectionIso S D).hom
        (Category.id_comp _))).val = _
  rw [fatUndercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp,
    functorProductSectionIso_sliceDiagram]

/-- On every simplicial probe the specialization extends by the literal
uncurried cone under the constant-shape fat-join isomorphism. -/
theorem functorFatUndercategorySectionIso_family (q : K ⟶ (ihom S).obj D)
    (a : A ⟶ fatUndercategory q) :
    extend (parameterHomEquiv S K D q)
      ((overSectionHomEquiv _ A).symm (a ≫ (functorFatUndercategorySectionIso q).hom)) =
        (constantFatJoinIso K A S).hom ≫ parameterHomEquiv S (fatJoin K A) D
          (fatUndercategoryHomEquiv q A a).val :=
  functorRelativeSection_family q _ (functorProductSectionIso_sliceDiagram q) a

/-- The product specialization sends each probe to its literal uncurried
extension, as in the existing functor-to-section comparison. -/
theorem functorFatUndercategorySectionIso_hom_apply (q : K ⟶ (ihom S).obj D)
    (a : A ⟶ fatUndercategory q) :
    a ≫ (functorFatUndercategorySectionIso q).hom = sectionSpaceHomComparison q A a := by
  apply (overSectionHomEquiv _ A).symm.injective
  apply (homEquiv (parameterHomEquiv S K D q) (constantShape A S)).injective
  apply Subtype.ext
  rw [homEquiv_apply_val, homEquiv_apply_val]
  rw [functorFatUndercategorySectionIso_family]
  change _ = extend _ ((overSectionHomEquiv _ A).symm
    (overSectionHomEquiv _ A (sectionHomEquiv q A a)))
  rw [Equiv.symm_apply_apply, extend_sectionHomEquiv]


end

end HigherToposTheory
