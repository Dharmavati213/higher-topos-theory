module

public import HigherToposTheory.Chapter4.FatJoin

/-!
# Products with fat joins

Taking a cartesian product preserves the pushouts defining a fat join.
The product parameter can be used in both factors, while retaining the
join's original cylinder coordinate. The comparison commutes with
evaluation at each point of the product parameter.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y T Z : SSet.{u}}

private theorem lowerProductPushout (X Y T : SSet.{u}) :
    IsPushout ((SSet.ι₀ : X ⊗ Y ⟶ _) ▷ T) (fst X Y ▷ T)
      (pushout.inl (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y) ▷ T)
      (pushout.inr (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y) ▷ T) :=
  (tensorRight T).map_isPushout (IsPushout.of_hasPushout _ _)

private theorem upperProductPushout (X Y T : SSet.{u}) :
    IsPushout (fatJoinUpperEnd X Y ▷ T) (snd X Y ▷ T)
      (pushout.inl (fatJoinUpperEnd X Y) (snd X Y) ▷ T)
      (pushout.inr (fatJoinUpperEnd X Y) (snd X Y) ▷ T) :=
  (tensorRight T).map_isPushout (IsPushout.of_hasPushout _ _)

private def productDesc (f : X ⊗ T ⟶ Z) (c : ((X ⊗ Y) ⊗ Δ[1]) ⊗ T ⟶ Z) (g : Y ⊗ T ⟶ Z)
    (hl : (SSet.ι₀ ▷ T) ≫ c = (fst X Y ▷ T) ≫ f)
    (hr : (SSet.ι₁ ▷ T) ≫ c = (snd X Y ▷ T) ≫ g) : fatJoin X Y ⊗ T ⟶ Z :=
  (upperProductPushout X Y T).desc ((lowerProductPushout X Y T).desc c f hl) g (by
    rw [fatJoinUpperEnd, comp_whiskerRight, Category.assoc, IsPushout.inl_desc, hr])

private theorem productDesc_inl (f : X ⊗ T ⟶ Z) (c : ((X ⊗ Y) ⊗ Δ[1]) ⊗ T ⟶ Z) (g : Y ⊗ T ⟶ Z)
    (hl : (SSet.ι₀ ▷ T) ≫ c = (fst X Y ▷ T) ≫ f)
    (hr : (SSet.ι₁ ▷ T) ≫ c = (snd X Y ▷ T) ≫ g) :
    (fatJoinInl X Y ▷ T) ≫ productDesc f c g hl hr = f := by
  rw [fatJoinInl, comp_whiskerRight, Category.assoc, productDesc, IsPushout.inl_desc, IsPushout.inr_desc]

private theorem productDesc_cylinder (f : X ⊗ T ⟶ Z) (c : ((X ⊗ Y) ⊗ Δ[1]) ⊗ T ⟶ Z) (g : Y ⊗ T ⟶ Z)
    (hl : (SSet.ι₀ ▷ T) ≫ c = (fst X Y ▷ T) ≫ f)
    (hr : (SSet.ι₁ ▷ T) ≫ c = (snd X Y ▷ T) ≫ g) :
    (fatJoinCylinder X Y ▷ T) ≫ productDesc f c g hl hr = c := by
  rw [fatJoinCylinder, comp_whiskerRight, Category.assoc, productDesc, IsPushout.inl_desc, IsPushout.inl_desc]

private theorem productDesc_inr (f : X ⊗ T ⟶ Z) (c : ((X ⊗ Y) ⊗ Δ[1]) ⊗ T ⟶ Z) (g : Y ⊗ T ⟶ Z)
    (hl : (SSet.ι₀ ▷ T) ≫ c = (fst X Y ▷ T) ≫ f)
    (hr : (SSet.ι₁ ▷ T) ≫ c = (snd X Y ▷ T) ≫ g) :
    (fatJoinInr X Y ▷ T) ≫ productDesc f c g hl hr = g :=
  IsPushout.inr_desc _ _ _ _

private def cylinderProduct (X Y T : SSet.{u}) : ((X ⊗ Y) ⊗ Δ[1]) ⊗ T ⟶ ((X ⊗ T) ⊗ (Y ⊗ T)) ⊗ Δ[1] :=
  lift (lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (snd _ _))
    (lift (fst _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _))) (fst _ _ ≫ snd _ _)

/-- Copy the product parameter to both factors of a fat join. -/
def fatJoinTensorComparison (X Y T : SSet.{u}) : (fatJoin X Y) ⊗ T ⟶ fatJoin (X ⊗ T) (Y ⊗ T) := by
  let c := cylinderProduct X Y T ≫ fatJoinCylinder (X ⊗ T) (Y ⊗ T)
  let b := lift (fst X Y ▷ T) (snd X Y ▷ T)
  have h₀ : ((SSet.ι₀ : X ⊗ Y ⟶ _) ▷ T) ≫ cylinderProduct X Y T = b ≫ SSet.ι₀ := rfl
  have h₁ : ((SSet.ι₁ : X ⊗ Y ⟶ _) ▷ T) ≫ cylinderProduct X Y T = b ≫ SSet.ι₁ := rfl
  apply productDesc (fatJoinInl _ _) c (fatJoinInr _ _)
  · rw [← Category.assoc, h₀, Category.assoc, ι₀_fatJoinCylinder, lift_fst_assoc]
  · rw [← Category.assoc, h₁, Category.assoc, ι₁_fatJoinCylinder, lift_snd_assoc]

/-- On the first inclusion the comparison is the actual first inclusion. -/
@[reassoc]
theorem fatJoinTensorComparison_inl (X Y T : SSet.{u}) :
    (fatJoinInl X Y ▷ T) ≫ fatJoinTensorComparison X Y T = fatJoinInl _ _ := by
  unfold fatJoinTensorComparison
  apply productDesc_inl

/-- On the second inclusion the comparison is the actual second inclusion. -/
@[reassoc]
theorem fatJoinTensorComparison_inr (X Y T : SSet.{u}) :
    (fatJoinInr X Y ▷ T) ≫ fatJoinTensorComparison X Y T = fatJoinInr _ _ := by
  unfold fatJoinTensorComparison
  apply productDesc_inr

private theorem fatJoinTensorComparison_cylinder (X Y T : SSet.{u}) :
    (fatJoinCylinder X Y ▷ T) ≫ fatJoinTensorComparison X Y T =
      cylinderProduct X Y T ≫ fatJoinCylinder _ _ := by
  unfold fatJoinTensorComparison
  apply productDesc_cylinder

private theorem parameterPoint_naturality {A B T : SSet.{u}} (f : A ⟶ B) (z : T _⦋0⦌) :
    f ≫ lift (𝟙 B) (SSet.const z) = lift (𝟙 A) (SSet.const z) ≫ (f ▷ T) := by
  rfl

/-- At a point of the product parameter, comparison is the fat join of the
inclusions at that same point. -/
@[reassoc]
theorem fatJoinTensorComparison_atPoint (X Y T : SSet.{u}) (z : T _⦋0⦌) :
    lift (𝟙 _) (SSet.const z) ≫ fatJoinTensorComparison X Y T =
      fatJoin.map (lift (𝟙 X) (SSet.const z)) (lift (𝟙 Y) (SSet.const z)) := by
  apply fatJoin.hom_ext
  · rw [← Category.assoc, parameterPoint_naturality, Category.assoc, fatJoinTensorComparison_inl,
      fatJoin.inl_map]
  · rw [← Category.assoc, parameterPoint_naturality, Category.assoc, fatJoinTensorComparison_cylinder,
      fatJoin.cylinder_map, ← Category.assoc]
    rfl
  · rw [← Category.assoc, parameterPoint_naturality, Category.assoc, fatJoinTensorComparison_inr,
      fatJoin.inr_map]

end

end HigherToposTheory
