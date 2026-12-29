module

import all HigherToposTheory.Chapter4.CoherentRealizationProducts
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.GeometricUniverseLift

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct (pair π₁ π₂)

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev P := SimplicialCategoryProduct.obj

/-- The actual nerve of a binary enriched label, with both inputs lifted
separately into the universe of spaces. -/
def liftedProductNerveLabel {A B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (P A B) KanCat.{u}) :
    U.obj (N.obj A) ⊗ U.obj (N.obj B) ⟶ spaces.{u} :=
  Functor.LaxMonoidal.μ U _ _ ≫ U.map (coherentNerveProductIso A B).hom ≫ liftedSimplicialNerveMap F

set_option backward.isDefEq.respectTransparency false in
theorem liftedProductNerveLabel_simplex {A B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (P A B) KanCat.{u}) (d : SimplexCategoryᵒᵖ)
    (a : (N.obj A).obj d) (b : (N.obj B).obj d) :
    (liftedProductNerveLabel F).app d (ULift.up a, ULift.up b) =
      (pair a b).comp SSet.{u} F := by
  have h : (coherentNerveProductIso A B).hom.app d (a, b) = pair a b := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit A B)
    · change _ ≫ π₁ A B = pair a b ≫ π₁ A B
      rw [SimplicialCategoryProduct.pair_π₁]
      exact congrArg (fun k : (N.obj A ⊗ N.obj B) ⟶ N.obj A ↦ k.app d (a,b))
        (coherentNerveProductIso_π₁ A B)
    · change _ ≫ π₂ A B = pair a b ≫ π₂ A B
      rw [SimplicialCategoryProduct.pair_π₂]
      exact congrArg (fun k : (N.obj A ⊗ N.obj B) ⟶ N.obj B ↦ k.app d (a,b))
        (coherentNerveProductIso_π₂ A B)
  have hu : (Functor.LaxMonoidal.μ U (N.obj A) (N.obj B)).app d (ULift.up a, ULift.up b) =
      ULift.up (a,b) := liftedProduct_apply (ULift.up a) (ULift.up b)
  simp only [liftedProductNerveLabel, NatTrans.comp_app, ConcreteCategory.comp_apply, hu]
  change ((coherentNerveProductIso A B).hom.app d (a,b)).comp SSet.{u} F = _
  rw [h]

set_option backward.isDefEq.respectTransparency false in
theorem liftedProductNerveLabel_precomp {A B A' B' : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (P A B) KanCat.{u}) (a : A' ⟶ A) (b : B' ⟶ B) :
    (U.map (N.map a) ⊗ₘ U.map (N.map b)) ≫ liftedProductNerveLabel F =
      liftedProductNerveLabel ((SimplicialCategoryProduct.map a b).comp SSet.{u} F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩,⟨y⟩⟩
  change (liftedProductNerveLabel F).app d (ULift.up (x ≫ a), ULift.up (y ≫ b)) = _
  rw [liftedProductNerveLabel_simplex, liftedProductNerveLabel_simplex, ← EnrichedFunctor.comp_assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem nerve_const_label {A : SmallSimplicialCategory.{u}} (a : A) (d : SimplexCategoryᵒᵖ)
    (s : (Δ[0] : SSet.{u}).obj d) :
    (SSet.const ((coherentNerveVertexEquiv A).symm a) : Δ[0] ⟶ N.obj A).app d s =
      constantLabel (cosimplicialThickening.obj d.unop) A a := by
  let v := (coherentNerveVertexEquiv A).symm a
  change (SimplicialThickening.functor (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap).comp
    SSet.{u} v = _
  have hv : v.obj ⟨⟨0⟩⟩ = a :=
    (coherentNerveVertexEquiv_eval v).symm.trans (Equiv.apply_symm_apply _ _)
  rw [← enrichedFunctor_pointThickening_eq_constant (C := ForgetEnrichment SSet.{u} A) v, hv]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp [EnrichedOver.constant, constantLabel]

set_option backward.isDefEq.respectTransparency false in
theorem liftedProductNerveLabel_atSource {A B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (P A B) KanCat.{u}) (a : A) :
    lift (SSet.const (ULift.up ((coherentNerveVertexEquiv A).symm a))) (𝟙 _) ≫
      liftedProductNerveLabel F =
        liftedSimplicialNerveMap ((pair (constantLabel B A a) (𝟙 B)).comp SSet.{u} F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨b⟩
  let v := (coherentNerveVertexEquiv A).symm a
  let z : (Δ[0] : SSet.{u}).obj d := (SSet.const (yonedaEquiv (𝟙 Δ[0]))).app d b
  change (liftedProductNerveLabel F).app d (ULift.up ((SSet.const v).app d z), ULift.up b) = _
  rw [liftedProductNerveLabel_simplex, nerve_const_label]
  change (pair (constantLabel _ A a) b).comp SSet.{u} F =
    b.comp SSet.{u} ((pair (constantLabel B A a) (𝟙 B)).comp SSet.{u} F)
  rw [← EnrichedFunctor.comp_assoc]
  congr 1


set_option backward.isDefEq.respectTransparency false in
theorem liftedProductNerveLabel_atTarget {A B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (P A B) KanCat.{u}) (b : B) :
    lift (𝟙 _) (SSet.const (ULift.up ((coherentNerveVertexEquiv B).symm b))) ≫
      liftedProductNerveLabel F =
        liftedSimplicialNerveMap ((pair (𝟙 A) (constantLabel A B b)).comp SSet.{u} F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a⟩
  let v := (coherentNerveVertexEquiv B).symm b
  let z : (Δ[0] : SSet.{u}).obj d := (SSet.const (yonedaEquiv (𝟙 Δ[0]))).app d a
  change (liftedProductNerveLabel F).app d (ULift.up a, ULift.up ((SSet.const v).app d z)) = _
  rw [liftedProductNerveLabel_simplex, nerve_const_label]
  change (pair a (constantLabel _ B b)).comp SSet.{u} F =
    a.comp SSet.{u} ((pair (𝟙 A) (constantLabel A B b)).comp SSet.{u} F)
  rw [← EnrichedFunctor.comp_assoc]
  congr 1

end
end HigherToposTheory
