import HigherToposTheory.Chapter5.CartesianParametrizedOvercategories

/-!
# A product diagram over a two-simplex

For the projection `Δ¹ × Δ² ⟶ Δ²` and the identity fibration of `Δ²`,
every edge of the induced map of parametrized overcategories is Cartesian.
The relative fat join projection supplies a section of the free-vertex
projection over the entire two-simplex.
-/

open CategoryTheory HigherToposTheory MonoidalCategory CartesianMonoidalCategory
  SSet ParametrizedFatOvercategory
open scoped Simplicial

universe u

namespace CartesianParametrizedOvercategoryExamples

noncomputable section

private abbrev D : SSet.{u} := Δ[2]
private abbrev p : (Δ[1] : SSet.{u}) ⊗ D ⟶ D := snd _ _

example (e : (Δ[1] : SSet.{u}) ⟶ obj (𝟙 D ≫ 𝟙 D) p) :
    IsCartesianEdge (map (𝟙 D) (𝟙 D) p) e := by
  have h : IsPointwiseCartesian (𝟙 D) p := fun _ _ ↦ isCartesianEdge_of_isIso _ _
  exact ((isCartesianFibration_map (isCartesianFibration_of_isIso (𝟙 D)) (𝟙 D) p h).2 e).2
    (isCartesianEdge_of_isIso _ _)

example : ∃ f : Over.mk (𝟙 D.{u}) ⟶ overObj (𝟙 D) p,
    f ≫ projectionOver (𝟙 D) p = 𝟙 (Over.mk (𝟙 D)) := by
  let A := Over.mk (𝟙 D.{u})
  let B := productOver (Δ[1] : SSet.{u}) D
  have hp : p ≫ 𝟙 D = snd (Δ[1] : SSet.{u}) D := Category.comp_id _
  let d : Extensions (𝟙 D) (𝟙 D) p hp :=
    ⟨Over.homMk (RelativeFatJoin.projection A B) (Category.comp_id _), by
      exact Over.OverMorphism.ext (RelativeFatJoin.inr_projection A B)⟩
  let f := (homEquiv (𝟙 D) (𝟙 D) p hp).symm d
  refine ⟨f, ?_⟩
  rw [← homEquiv_inl (𝟙 D) (𝟙 D) p hp, show homEquiv (𝟙 D) (𝟙 D) p hp f = d from
    Equiv.apply_symm_apply _ _]
  exact Over.OverMorphism.ext (RelativeFatJoin.inl_projection A B)

end
end CartesianParametrizedOvercategoryExamples
