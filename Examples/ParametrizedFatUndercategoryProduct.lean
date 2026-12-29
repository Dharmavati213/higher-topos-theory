module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProduct

/-!
A family of diagrams in `Δ¹ × Δ¹` follows the diagonal of the two factors.
The inclusion of the 0-to-1 edge into `Δ²` preserves a Cartesian edge of
the parametrized fat undercategory over the original parameter interval.
-/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

namespace ParametrizedFatUndercategoryProductExamples

noncomputable section

private abbrev Interval := (Δ[1] : SSet.{1})
private abbrev Triangle := (Δ[2] : SSet.{1})
private abbrev J := constantShape Interval Interval
private abbrev X := constantShape Interval Interval
private abbrev base := Over.mk (𝟙 Interval)

private def q : J ⟶ X :=
  Over.homMk (lift J.hom J.hom) (by simp)

private def apex : base ⟶ X :=
  Over.homMk (lift (𝟙 Interval) (𝟙 Interval)) (by simp)

private def cylinder : RelativeFatJoin.cylinderOver J base ⟶ X :=
  Over.homMk (lift (RelativeFatJoin.cylinderProjection J base)
    (RelativeFatJoin.cylinderProjection J base)) (by simp)

private def cone : RelativeFatJoin.obj J base ⟶ X :=
  RelativeFatJoin.descOver J base q cylinder apex
    (by
      apply CartesianMonoidalCategory.hom_ext <;> simp [q, cylinder])
    (by
      have h : RelativeFatJoin.first J base ≫ J.hom = RelativeFatJoin.second J base :=
        pullback.condition
      apply CartesianMonoidalCategory.hom_ext <;> simpa [cylinder, apex] using h)

private def sectionCone : base ⟶ obj q := (homEquiv q base).symm ⟨cone, by simp [cone]⟩

private def target : (Δ[0] : SSet.{1}) ⟶ (obj q).left :=
  stdSimplex.δ 0 ≫ sectionCone.left

private def edgeInTriangle : Interval ⟶ Triangle := stdSimplex.δ (2 : Fin 3)

/-- The edge to the selected cone over vertex one stays Cartesian after
postcomposition. Both edges cover the identity of the parameter interval. -/
example :
    ∃ f : Interval ⟶ (obj q).left,
      stdSimplex.δ 0 ≫ f = target ∧ f ≫ (obj q).hom = 𝟙 Interval ∧
        IsCartesianEdge (obj q).hom f ∧
        IsCartesianEdge (obj (q ≫ constantShapeMap Interval edgeInTriangle)).hom
          (f ≫ (postcomp q (constantShapeMap Interval edgeInTriangle)).left) ∧
        f ≫ (postcomp q (constantShapeMap Interval edgeInTriangle)).left ≫
          (obj (q ≫ constantShapeMap Interval edgeInTriangle)).hom = 𝟙 Interval := by
  have ht : target ≫ (obj q).hom = stdSimplex.δ 0 ≫ 𝟙 Interval := by
    rw [target, Category.assoc, Over.w sectionCone]
    rfl
  obtain ⟨f, h₀, hBase, hCart⟩ :=
    (isCartesianFibration_parametrizedProductProjection Interval q).2 (𝟙 Interval) target ht
  exact ⟨f, h₀, hBase, hCart, isCartesianEdge_postcomp_constantShapeMap Interval q edgeInTriangle hCart,
    (congrArg (f ≫ ·) (postcomp_constantShapeMap_hom q edgeInTriangle)).trans hBase⟩

end

end ParametrizedFatUndercategoryProductExamples
