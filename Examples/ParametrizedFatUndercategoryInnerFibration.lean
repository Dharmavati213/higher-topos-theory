module

import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryInnerFibration
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
A point at the lower interval vertex varies over the whole parameter triangle.
The cylinder runs to the upper vertex while keeping the parameter fixed.
-/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

namespace ParametrizedFatUndercategoryInnerFibrationExamples

noncomputable section

private abbrev S : SSet.{1} := Δ[2]
private abbrev OrdinalInterval : SSet.{1} := Δ[1]
private abbrev J := constantShape (Δ[0] : SSet.{1}) S
private abbrev X := constantShape OrdinalInterval S
private abbrev base : Over S := Over.mk (𝟙 S)

private def q : J ⟶ X :=
  Over.homMk (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) J.hom) (by simp)

private def p : X ⟶ base := Over.homMk X.hom (Category.comp_id _)

private def apex : base ⟶ X :=
  Over.homMk (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 S)) (by simp)

private def cylinderMap : RelativeFatJoin.cylinderOver J base ⟶ X :=
  Over.homMk (lift (snd _ _) (RelativeFatJoin.cylinderProjection J base)) (by simp)

private def sectionCone : RelativeFatJoin.obj J base ⟶ X :=
  RelativeFatJoin.descOver J base q cylinderMap apex
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [cylinderMap, q, SSet.ι₀, SSet.comp_const]
      · simp [cylinderMap, q])
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [cylinderMap, apex, SSet.ι₁, SSet.comp_const]
      · simpa [cylinderMap, apex, RelativeFatJoin.first, RelativeFatJoin.second] using
          (pullback.condition (f := J.hom) (g := base.hom)))

private def a : base ⟶ obj q :=
  (homEquiv q base).symm ⟨sectionCone, by simp [sectionCone]⟩

private def b : base ⟶ obj (q ≫ p) := a ≫ postcomp q p

/-- The horn over the identity triangle extends with both boundary and base
equations. The source and target of postcomposition are different slices. -/
example :
    ∃ t : S ⟶ (obj q).left,
      (horn 2 1).ι ≫ t = (horn 2 1).ι ≫ a.left ∧
        t ≫ (postcomp q p).left = b.left ∧ t ≫ (obj q).hom = 𝟙 S := by
  let : InnerFibration p.left := by
    change InnerFibration (snd OrdinalInterval S)
    infer_instance
  let := innerFibration_postcomp_constantShape (Δ[0] : SSet.{1}) q p
  have chi : innerAnodyneExtensions (horn.{1} 2 1).ι :=
    innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have sq : CommSq ((horn 2 1).ι ≫ a.left) (horn 2 1).ι (postcomp q p).left b.left :=
    ⟨Category.assoc _ _ _⟩
  obtain ⟨fill⟩ := ((chi _ (mem_innerFibrations _)).sq_hasLift sq).exists_lift
  exact ⟨fill.l, fill.fac_left, fill.fac_right, by
    rw [← Over.w (postcomp q p), ← Category.assoc, fill.fac_right]
    exact Over.w b⟩

end

end ParametrizedFatUndercategoryInnerFibrationExamples
