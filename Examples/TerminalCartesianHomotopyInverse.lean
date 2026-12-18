import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.TerminalCartesianHomotopyInverse
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory
open scoped Simplicial

universe u

namespace TerminalCartesianHomotopyInverseExamples

private abbrev projection : coherentIso.{u} ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

-- The source hypothesis is checked on the actual strict vertex fiber.
private theorem strictFiberCategoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence
      (pullback.map (projection ≫ 𝟙 _) (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (𝟙 _)
        projection (𝟙 _) (𝟙 _) (by simp) (by simp)) :=
  (isCategoricalEquivalence_strictFiberMap_iff_of_isTerminal
    stdSimplex.isTerminalObj₀ projection (𝟙 _) (𝟙 _)).2
    (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{u}) .zero).1

-- The projection identifies the two vertices. The first cylinder therefore
-- has distinct endpoints: the composite through the point and the identity.
example : ∃ (r : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})
    (HX : coherentIso.{u} ⊗ Δ[1] ⟶ coherentIso.{u})
    (HY : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0]),
    SSet.ι₀ ≫ HX = projection ≫ r ∧ SSet.ι₁ ≫ HX = 𝟙 _ ∧ SSet.ι₀ ≫ HX ≠ SSet.ι₁ ≫ HX ∧
    SSet.ι₀ ≫ HY = r ≫ projection ∧ SSet.ι₁ ≫ HY = 𝟙 _ ∧
    HX ≫ projection = stdSimplex.isTerminalObj₀.from _ ∧
    HY = stdSimplex.isTerminalObj₀.from _ ∧
    IsCartesianEdge projection (lift (SSet.const coherentIso.x₁) (𝟙 _) ≫ HX) ∧
    IsCartesianEdge (𝟙 (Δ[0] : SSet.{u}))
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ HY) := by
  have hCat : SimplicialMap.IsCategoricalEquivalence projection :=
    (isCategoricalEquivalence_strictFiberMap_iff_of_isTerminal
      stdSimplex.isTerminalObj₀ projection (𝟙 _) (𝟙 _)).1 strictFiberCategoricalEquivalence
  obtain ⟨r, -, -, ⟨HX, hX₀, hX₁, hBaseX, hX⟩, ⟨HY, hY₀, hY₁, hBaseY, hY⟩⟩ :=
    exists_cartesianHomotopyInverse_of_isTerminal stdSimplex.isTerminalObj₀ projection (𝟙 _)
      (by
        simpa only [Category.comp_id] using MarkedSSet.isCartesianFibration_toPoint coherentIso.{u})
      (isCartesianFibration_of_isIso _) hCat
  refine ⟨r, HX, HY, hX₀, hX₁, ?_, hY₀, hY₁, ?_, ?_, ?_, hY _⟩
  · rw [hX₀, hX₁]
    intro h
    let x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const coherentIso.x₀
    let y : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const coherentIso.x₁
    have hxy : x ≫ projection = y ≫ projection := stdSimplex.isTerminalObj₀.hom_ext _ _
    have same : x = y := by
      simpa only [Category.assoc, h, Category.comp_id] using
        congrArg (fun g ↦ g ≫ r) hxy
    exact coherentIso_x₀_ne_x₁ (by
      simpa only [x, y, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv same)
  · have h : HX ≫ projection = fst _ _ ≫ projection := by
      simpa only [Category.comp_id] using hBaseX
    exact h.trans (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · have h : HY = fst _ _ := by simpa only [Category.comp_id] using hBaseY
    exact h.trans (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simpa only [Category.comp_id] using hX coherentIso.x₁

end TerminalCartesianHomotopyInverseExamples
