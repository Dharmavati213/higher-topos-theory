module

import HigherToposTheory.Chapter1.SimplicialCategoryProducts
import all LeanFormalizations.Quasicategories.SimplicialEnrichedCollage
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct

variable {A B C : SmallSimplicialCategory.{u}} (F : B ⟶ C)

private abbrev F' := SimplicialCategoryProduct.map (𝟙 A) F

private def productCollageObj :
    (SimplicialCategoryProduct.obj A (simplicialCollage F)) →
      simplicialCollage (F' (A := A) F) := by
  rintro ⟨a, b | c⟩
  · exact Sum.inl (a, b)
  · exact Sum.inr (a, c)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A pointwise collection of collage extensions gives an enriched functor
on the product of the parameter category with the original collage. -/
def productToCollage : (SimplicialCategoryProduct.obj A (simplicialCollage F)) ⟶
    simplicialCollage (F' (A := A) F) where
  obj := productCollageObj F
  map
    | (a, .inl b), (a', .inl b') => 𝟙 _
    | (a, .inl b), (a', .inr c') => 𝟙 _
    | (a, .inr c), (a', .inr c') => 𝟙 _
    | (a, .inr c), (a', .inl b') => snd _ _
  map_id := by
    rintro ⟨a, b | c⟩ <;> exact Category.comp_id _
  map_comp := by
    rintro ⟨a, b | b⟩ ⟨a', c | c⟩ ⟨a'', d | d⟩
    all_goals
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨f, g⟩, ⟨h, k⟩⟩
    all_goals first
      | rfl
      | exact (SimplicialEnrichedCollage.empty_obj_elim g).elim
      | exact (SimplicialEnrichedCollage.empty_obj_elim k).elim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem productToCollage_source :
    SimplicialCategoryProduct.map (𝟙 A) (collageSource F) ≫ productToCollage F =
      collageSource (F' (A := A) F) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩
  simp only [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem productToCollage_target :
    SimplicialCategoryProduct.map (𝟙 A) (collageTarget F) ≫ productToCollage F =
      collageTarget (F' (A := A) F) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩
  simp only [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g⟩
  rfl

end
end HigherToposTheory
