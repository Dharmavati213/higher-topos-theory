module

import all HigherToposTheory.Chapter2.SimplicialWalkingArrow
import all HigherToposTheory.Chapter5.PrintedYoneda

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {K : SSet.{u}} {E : Type v} [EnrichedCategory SSet.{u} E]
  (X Y : E) (f : K ⟶ (X ⟶[SSet.{u}] Y))

private abbrev W := SimplicialWalkingArrow.asSCat K

private def walkingLabelObj : W (K := K) → E := by
  rintro ⟨a⟩
  cases a
  · exact X
  · exact Y

set_option backward.isDefEq.respectTransparency false in
private theorem walkingLabel_e_id_comp (a b : E) (n : SimplexCategoryᵒᵖ)
    (z : (a ⟶[SSet.{u}] b).obj n) :
    (eComp SSet.{u} a a b).app n ((eId SSet.{u} a).app n PUnit.unit, z) = z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} a b) n) z

set_option backward.isDefEq.respectTransparency false in
private theorem walkingLabel_e_comp_id (a b : E) (n : SimplexCategoryᵒᵖ)
    (z : (a ⟶[SSet.{u}] b).obj n) :
    (eComp SSet.{u} a b b).app n (z, (eId SSet.{u} b).app n PUnit.unit) = z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} a b) n) z

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial map to the Hom between two objects gives an enriched label of
the actual two-object walking arrow, also when the object universe is larger. -/
def walkingArrowLabel : EnrichedFunctor SSet.{u} (W (K := K)) E where
  obj := walkingLabelObj X Y
  map
    | ⟨false⟩, ⟨false⟩ => eId SSet.{u} X
    | ⟨false⟩, ⟨true⟩ => f
    | ⟨true⟩, ⟨false⟩ => SSet.Subcomplex.isInitialBot.to _
    | ⟨true⟩, ⟨true⟩ => eId SSet.{u} Y
  map_id := by
    rintro ⟨a⟩
    cases a <;> exact Category.id_comp _
  map_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    cases a <;> cases b <;> cases c <;>
      apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;> rintro ⟨e, h⟩
    all_goals try first
      | exact (HigherToposTheory.SimplicialWalkingArrow.empty_elim e).elim
      | exact (HigherToposTheory.SimplicialWalkingArrow.empty_elim h).elim
    · cases e
      cases h
      exact (walkingLabel_e_id_comp X X n _).symm
    · cases e
      exact (walkingLabel_e_id_comp X Y n _).symm
    · cases h
      exact (walkingLabel_e_comp_id X Y n _).symm
    · cases e
      cases h
      exact (walkingLabel_e_id_comp Y Y n _).symm



set_option backward.isDefEq.respectTransparency false in
/-- An enriched functor on the walking arrow is determined by its two values
and its map of the forward simplicial Hom. -/
theorem walkingArrowLabel_of (T : EnrichedFunctor SSet.{u} (W (K := K)) E) :
    walkingArrowLabel (T.obj (SimplicialWalkingArrow.source K))
      (T.obj (SimplicialWalkingArrow.target K))
      (T.map (SimplicialWalkingArrow.source K) (SimplicialWalkingArrow.target K)) = T := by
  refine EnrichedFunctor.ext SSet.{u} ?_ ?_
  · rintro ⟨a⟩
    cases a <;> rfl
  · rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b
    all_goals simp only [eqToHom_refl, Category.comp_id]
    · let a := SimplicialWalkingArrow.source K
      change eId SSet.{u} (T.obj a) = T.map a a
      have h := T.map_id a
      change (𝟙 _) ≫ T.map a a = _ at h
      rw [Category.id_comp] at h
      exact h.symm
    · rfl
    · exact SSet.Subcomplex.isInitialBot.hom_ext _ _
    · let a := SimplicialWalkingArrow.target K
      change eId SSet.{u} (T.obj a) = T.map a a
      have h := T.map_id a
      change (𝟙 _) ≫ T.map a a = _ at h
      rw [Category.id_comp] at h
      exact h.symm

section Transformation

variable {K : SSet.{u}} {E : Type v} [EnrichedCategory SSet.{u} E]
  {X₀ X₁ Y₀ Y₁ : E} (f : K ⟶ X₀ ⟶[SSet.{u}] X₁) (g : K ⟶ Y₀ ⟶[SSet.{u}] Y₁)
  (α₀ : 𝟙_ SSet.{u} ⟶ X₀ ⟶[SSet.{u}] Y₀) (α₁ : 𝟙_ SSet.{u} ⟶ X₁ ⟶[SSet.{u}] Y₁)
  (h : ∀ (n : SimplexCategoryᵒᵖ) (k : K.obj n),
    (eComp SSet.{u} X₀ X₁ Y₁).app n (f.app n k, α₁.app n PUnit.unit) =
      (eComp SSet.{u} X₀ Y₀ Y₁).app n (α₀.app n PUnit.unit, g.app n k))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality between two walking-arrow labels is the equality on the
entire mixed simplicial Hom. -/
def walkingArrowLabelTransformation :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (walkingArrowLabel X₀ X₁ f) (walkingArrowLabel Y₀ Y₁ g) where
  app
    | ⟨false⟩ => α₀
    | ⟨true⟩ => α₁
  naturality := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;> apply SSet.hom_ext <;> intro n <;>
      apply ConcreteCategory.hom_ext <;> rintro ⟨⟨⟩, k⟩
    · cases k
      exact (walkingLabel_e_id_comp X₀ Y₀ n _).trans (walkingLabel_e_comp_id X₀ Y₀ n _).symm
    · exact h n k
    · exact (HigherToposTheory.SimplicialWalkingArrow.empty_elim k).elim
    · cases k
      exact (walkingLabel_e_id_comp X₁ Y₁ n _).trans (walkingLabel_e_comp_id X₁ Y₁ n _).symm

end Transformation

end
end HigherToposTheory
