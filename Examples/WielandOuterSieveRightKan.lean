module

import HigherToposTheory.Chapter7.WielandOuterSieveRightKan
import HigherToposTheory.Chapter7.WielandLoopSpacePresheaf

/-! The loop-space diagram on a sieve containing the level-one projection
and the identity at level zero. -/

open CategoryTheory HigherToposTheory SSet
open HigherToposTheory.SieveFactorization HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheoryExamples.WielandOuterSieveRightKan

noncomputable section

private abbrev I := orbitInclusion 2
private abbrev U : WielandObj 2 := ⟨1⟩
private abbrev V : WielandObj 2 := ⟨0⟩
private abbrev π₀ : U ⟶ V := proj (Nat.zero_le 1)
private abbrev R : Sieve (I.obj V) := ⊤
private abbrev s := R.arrows.categoryMk (𝟙 (I.obj V)) trivial
private abbrev t := R.arrows.categoryMk (I.map π₀) trivial

private def triangle : CostructuredArrow (outerProjection I R) s :=
  CostructuredArrow.mk (Y := (⟨t, CostructuredArrow.mk (𝟙 (I.obj U))⟩ : Total I R))
    (ObjectProperty.homMk (Over.homMk (I.map π₀) (Category.comp_id _)))

private abbrev loops :=
  orbitFactorizationDiagram R (circleLoopSpaceDiagram 2 (TopCat.of (wielandCircle 2 2)))

example :
    ∃ H : LeftExtensionCylinder (opFunctor.map (orbitOuterIndexMap R)) ⟶ spaces.{0}.op,
      LeftExtensionCylinder.sourceIn _ ≫ H = opFunctor.map loops := by
  obtain ⟨_, _, hE⟩ := exists_orbitOuterRightExtension R
  obtain ⟨H, hSource, _, _⟩ := hE loops
  exact ⟨H, hSource⟩

example :
    let f := (CostructuredArrow.proj (outerProjection I R) s ⋙ outerProjection I R).map
      ((pushProbeAdj I R s).unit.app triangle)
    f.hom.left = I.map π₀ ∧ ¬ IsIso f := by
  dsimp only [Functor.comp_map]
  change ((pushProbeAdj I R s).unit.app triangle).left.base.hom.left = I.map π₀ ∧
    ¬ IsIso ((pushProbeAdj I R s).unit.app triangle).left.base
  rw [unit_outer]
  refine ⟨rfl, fun h ↦ ?_⟩
  let : IsIso triangle.hom := h
  have hπ : IsIso (I.map π₀) := R.arrows.diagram.map_isIso triangle.hom
  have : IsIso π₀ := isIso_of_reflects_iso π₀ I
  exact Nat.not_succ_le_zero 0 (le_of_hom (inv π₀))

end
end HigherToposTheoryExamples.WielandOuterSieveRightKan
