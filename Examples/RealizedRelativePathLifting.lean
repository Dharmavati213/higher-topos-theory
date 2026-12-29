module

import HigherToposTheory.Chapter1.RealizedRelativePathLifting
import Mathlib.Topology.Algebra.Order.Field

/-! Lift paths from zero to one in the real line, with the identity
parameter path prescribed over both boundary vertices of the realized
interval. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial Topology unitInterval

namespace RelativePathLiftingExamples

noncomputable section

private abbrev line := TopCat.of ℝ
private abbrev point := TopCat.of PUnit
private abbrev interval : SSet.{0} := Δ[1]
private abbrev i := (SSet.boundary.{0} 1).ι

private def projection : line ⟶ point := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)

private theorem lineContracts :
    (ContinuousMap.id ℝ).Homotopic (ContinuousMap.const _ (0 : ℝ)) :=
  ⟨⟨⟨fun z ↦ (1 - z.1.val) * z.2,
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd⟩,
    fun x ↦ by simp, fun x ↦ by simp⟩⟩

private theorem projection_lifts {A B : SSet.{0}} (j : A ⟶ B) [Mono j] :
    HasLiftingProperty (toTop.map j) projection := by
  constructor
  intro a b _
  obtain ⟨l, hl⟩ := extend_into_contractible j line ⟨0, lineContracts⟩ a.hom
  exact CommSq.HasLift.mk'
    { l := TopCat.ofHom l
      fac_left := by
        apply TopCat.ext
        exact hl
      fac_right := by
        apply TopCat.ext
        intro x
        exact Subsingleton.elim _ _ }

private def sidePath : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private def side : |(SSet.boundary.{0} 1 : SSet)| ⟶ TopCat.of C(I, line) :=
  TopCat.ofHom (ContinuousMap.const _ sidePath)

private def pathData : relativePathTarget projection :=
  ⟨(0, 1, ContinuousMap.const _ PUnit.unit), rfl, rfl⟩

private def ends : |interval| ⟶ relativePathTarget projection :=
  TopCat.ofHom (ContinuousMap.const _ pathData)

example :
    ∃ l : |interval| ⟶ TopCat.of C(I, line),
      (∀ x, l x 0 = 0 ∧ l x 1 = 1) ∧
        (∀ x t, l (toTop.map i x) t = t.val) ∧
        l ≫ relativePathMap projection = ends := by
  let := relativePathMap_hasLiftingProperty projection (by
    intro A B j hj
    exact projection_lifts j) i
  let sq : CommSq side (toTop.map i) (relativePathMap projection) ends := ⟨by
    apply TopCat.ext
    intro x
    change relativePathMap projection sidePath = pathData
    rw [relativePathMap_apply]
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (ContinuousMap.ext (fun _ ↦ Subsingleton.elim _ _)))⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · intro x
    have h := ConcreteCategory.congr_hom sq.fac_right x
    change relativePathMap projection (sq.lift x) = pathData at h
    rw [relativePathMap_apply] at h
    exact ⟨congrArg (fun q : relativePathTarget projection ↦ q.val.1) h,
      congrArg (fun q : relativePathTarget projection ↦ q.val.2.1) h⟩
  · intro x t
    exact congrArg (fun h : C(I, line) ↦ h t) (ConcreteCategory.congr_hom sq.fac_left x)

end
end RelativePathLiftingExamples
