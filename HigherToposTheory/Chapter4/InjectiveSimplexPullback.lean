module

public import HigherToposTheory.Chapter4.InjectiveSimplexNerve
public import HigherToposTheory.Chapter4.OppositeSimplexLeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# The injective simplex pullback

Step (3) of [HTT Variant 4.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=273)
(April 2017, printed p. 255) uses the pullback square of nerves of opposite
categories formed by the injective simplex category and the semisimplex inclusion.
A functor into the category of simplices lifts to the injective wide subcategory
when its projected ordinal arrows come from the semisimplex category. Passing to
nerves preserves this pullback. In particular, both vertical maps are left fibrations.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.InjectiveSimplexCategory

noncomputable section

/-- The inclusion of the opposite semisimplex category in the opposite simplex category,
with both bases lifted to the simplicial universe. -/
@[expose]
def oppositeSemiSimplexInclusion : AsSmall.{u} SemiSimplexCategoryᵒᵖ ⥤
    AsSmall.{u} SimplexCategoryᵒᵖ :=
  AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory.op ⋙ AsSmall.up

private abbrev oppositeInclusion (K : SSet.{u}) :=
  (wideSubcategoryInclusion (injectiveSimplexMaps K)).op

/-- The left vertical projection in the injective simplex square. -/
@[expose]
def oppositeProjection (K : SSet.{u}) :
    (InjectiveSimplexCategory K)ᵒᵖ ⥤ AsSmall.{u} SemiSimplexCategoryᵒᵖ :=
  (toSemiSimplexCategory K).op ⋙ AsSmall.up

private theorem oppositeInclusion_comp_projection (K : SSet.{u}) :
    oppositeInclusion K ⋙ CategoryOfSimplices.oppositeProjection K =
      oppositeProjection K ⋙ oppositeSemiSimplexInclusion.{u} :=
  congrArg (fun F : InjectiveSimplexCategory K ⥤ SimplexCategory ↦ F.op ⋙ AsSmall.up)
    (toSemiSimplexCategory_comp K).symm

instance : oppositeSemiSimplexInclusion.{u}.Faithful where
  map_injective {x y} {f g} h := by
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply SemiSimplexCategory.toSimplexCategory.map_injective
    exact congrArg (fun k ↦ k.down.unop) h

private theorem functor_ext_of_comp_eq {A B C : Type u} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] (i : B ⥤ C) [i.Faithful] (hi : Function.Injective i.obj)
    {F G : A ⥤ B} (h : F ⋙ i = G ⋙ i) : F = G := by
  refine CategoryTheory.Functor.ext (fun a ↦ hi (Functor.congr_obj h a)) fun a b f ↦ ?_
  apply i.map_injective
  simpa only [Functor.map_comp, eqToHom_map, Functor.comp_map, Functor.comp_obj] using
    Functor.congr_hom h f

private theorem oppositeSemiSimplexInclusion_obj_injective :
    Function.Injective (oppositeSemiSimplexInclusion.{u}).obj := by
  intro x y h
  apply ULift.ext
  apply unop_injective
  exact SemiSimplexCategory.ext (congrArg (fun z : AsSmall.{u} SimplexCategoryᵒᵖ ↦ (ULift.down z).unop.len) h)

private theorem injectiveSimplexMaps_of_compatible {K : SSet.{u}}
    {A : Type u} [Category.{u} A]
    (a : A ⥤ (CategoryOfSimplices K)ᵒᵖ)
    (b : A ⥤ AsSmall.{u} SemiSimplexCategoryᵒᵖ)
    (h : a ⋙ CategoryOfSimplices.oppositeProjection K =
      b ⋙ oppositeSemiSimplexInclusion.{u}) {x y : A} (f : x ⟶ y) :
    injectiveSimplexMaps K (a.map f).unop := by
  have h' : a ⋙ (CategoryOfSimplices.toComma K ⋙ CostructuredArrow.proj stdSimplex K).op =
      b ⋙ AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory.op :=
    congrArg (fun F : A ⥤ AsSmall.{u} SimplexCategoryᵒᵖ ↦ F ⋙ AsSmall.down) h
  have hx : SemiSimplexCategory.toSimplexCategory.obj (ULift.down (b.obj x)).unop =
      ((CategoryOfSimplices.toComma K).obj (a.obj x).unop).left :=
    congrArg Opposite.unop (Functor.congr_obj h' x).symm
  have hy : ((CategoryOfSimplices.toComma K).obj (a.obj y).unop).left =
      SemiSimplexCategory.toSimplexCategory.obj (ULift.down (b.obj y)).unop :=
    congrArg Opposite.unop (Functor.congr_obj h' y)
  let θ := SemiSimplexCategory.toSimplexCategory.map (b.map f).down.unop
  have hm := congrArg Quiver.Hom.unop (Functor.congr_hom h' f)
  simp only [CategoryTheory.unop_comp, CategoryTheory.eqToHom_unop, Category.assoc] at hm
  change ((CategoryOfSimplices.toComma K).map (a.map f).unop).left =
    eqToHom hy ≫ θ ≫ eqToHom hx at hm
  change Mono ((CategoryOfSimplices.toComma K).map (a.map f).unop).left
  rw [hm]
  let := mono_comp θ (eqToHom hx)
  exact mono_comp _ _

private theorem oppositeSquare_isPullback_cat (K : SSet.{u}) :
    IsPullback (oppositeInclusion K).toCatHom (oppositeProjection K).toCatHom
      (CategoryOfSimplices.oppositeProjection K).toCatHom oppositeSemiSimplexInclusion.{u}.toCatHom := by
  apply IsPullback.mk' (congrArg Functor.toCatHom (oppositeInclusion_comp_projection K))
  · intro A a b hab _
    have h := functor_ext_of_comp_eq (oppositeInclusion K)
      (fun x y e ↦ unop_injective (WideSubcategory.ext (congrArg Opposite.unop e)))
      (congrArg Cat.Hom.toFunctor hab)
    exact congrArg Functor.toCatHom h
  · intro A a b hab
    have h := congrArg Cat.Hom.toFunctor hab
    let lift : A ⥤ (InjectiveSimplexCategory K)ᵒᵖ :=
      { obj x := op ⟨(a.toFunctor.obj x).unop⟩
        map f := (show (⟨(a.toFunctor.obj _).unop⟩ : InjectiveSimplexCategory K) ⟶
          ⟨(a.toFunctor.obj _).unop⟩ from
          ⟨(a.toFunctor.map f).unop, injectiveSimplexMaps_of_compatible _ _ h f⟩).op
        map_id x := Quiver.Hom.unop_inj (WideSubcategory.hom_ext _
          (congrArg Quiver.Hom.unop (a.toFunctor.map_id x)))
        map_comp f g := Quiver.Hom.unop_inj (WideSubcategory.hom_ext _
          (congrArg Quiver.Hom.unop (a.toFunctor.map_comp f g))) }
    have hfst : lift ⋙ oppositeInclusion K = a.toFunctor := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ ?_
      change a.toFunctor.map f = eqToHom (rfl : a.toFunctor.obj _ = _) ≫
        a.toFunctor.map f ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    refine ⟨lift.toCatHom, congrArg Functor.toCatHom hfst, ?_⟩
    apply congrArg Functor.toCatHom
    apply functor_ext_of_comp_eq oppositeSemiSimplexInclusion.{u}
      oppositeSemiSimplexInclusion_obj_injective
    calc
      _ = lift ⋙ (oppositeInclusion K ⋙ CategoryOfSimplices.oppositeProjection K) :=
        congrArg (lift ⋙ ·) (oppositeInclusion_comp_projection K).symm
      _ = _ := (congrArg (· ⋙ CategoryOfSimplices.oppositeProjection K) hfst).trans h

/-- The opposite nerve of the injective simplex category is the pullback of the actual
opposite simplex projection along the semisimplex inclusion. -/
theorem oppositeNerve_isPullback (K : SSet.{u}) :
    IsPullback (nerveMap (wideSubcategoryInclusion (injectiveSimplexMaps K)).op)
      (nerveMap (oppositeProjection K)) (nerveMap (CategoryOfSimplices.oppositeProjection K))
      (nerveMap oppositeSemiSimplexInclusion.{u}) := by
  let := nerveAdjunction.{u}.rightAdjoint_preservesLimits
  exact (oppositeSquare_isPullback_cat K).map nerveFunctor

/-- The left vertical projection is a left fibration by pulling back the right vertical one. -/
theorem isLeftFibration_nerveMap_oppositeProjection (K : SSet.{u}) :
    IsLeftFibration (nerveMap (oppositeProjection K)) := by
  intro n i hi
  let := CategoryOfSimplices.isLeftFibration_nerveMap_oppositeProjection K n i hi
  exact (oppositeNerve_isPullback K).hasLiftingProperty _

end

end HigherToposTheory.InjectiveSimplexCategory
