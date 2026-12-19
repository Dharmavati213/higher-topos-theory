module

import HigherToposTheory.Chapter1.SingularHomotopyComparison

/-!
# Homotopy from the realized interval to its right endpoint

The domain is the simplicial interval at universe `u + 1`. The target is a
universe lift of the ordinary real unit interval. We transpose the map
`(t, x) ↦ max t x` in both directions and recover its time dependence.
-/

open CategoryTheory HigherToposTheory Simplicial SSet
open scoped unitInterval

universe u

noncomputable section

private abbrev interval : SSet.{u + 1} := Δ[1]

private abbrev liftedInterval : CompactlyGeneratedWeakHausdorff.{u + 1} :=
  ⟨CompactlyGenerated.of (ULift.{u + 1} I), isWeakHausdorff_of_t2 _⟩

private def intervalChart : |interval.{u}| ≃ₜ ULift.{u + 1} I :=
  TopCat.homeoOfIso stdSimplex.toTopObjIsoI

private def initialMap : interval.{u} ⟶ cgSingular.obj liftedInterval.{u} :=
  (cgGeometricRealizationAdjunction.homEquiv interval liftedInterval)
    (cgHom (intervalChart : C(|interval.{u}|, ULift.{u + 1} I)))

private def finalMap : interval.{u} ⟶ cgSingular.obj liftedInterval.{u} :=
  SSet.const ((TopologicalCategory.singularVertexEquiv liftedInterval.{u}).symm (ULift.up 1))

private theorem initialMap_adjoint :
    singularAdjoint initialMap.{u} = (intervalChart : C(|interval.{u}|, ULift.{u + 1} I)) := by
  unfold initialMap singularAdjoint
  rw [Equiv.symm_apply_apply]
  rfl

private theorem finalMap_adjoint :
    singularAdjoint finalMap.{u} = ContinuousMap.const _ (ULift.up 1) := by
  rw [finalMap, singularAdjoint_const, Equiv.apply_symm_apply]

private def intervalHomotopy :
    (singularAdjoint initialMap.{u}).Homotopy (singularAdjoint finalMap.{u}) where
  toFun z := ULift.up (max z.1 (intervalChart z.2).down)
  continuous_toFun := continuous_uliftUp.comp
    (continuous_fst.max (continuous_uliftDown.comp (intervalChart.continuous.comp continuous_snd)))
  map_zero_left x := by
    rw [initialMap_adjoint]
    change ULift.up (max 0 (intervalChart x).down) = intervalChart x
    rw [max_eq_right (unitInterval.nonneg')]
  map_one_left x := by
    rw [finalMap_adjoint]
    change ULift.up (max 1 (intervalChart x).down) = ULift.up 1
    rw [max_eq_left (unitInterval.le_one')]

/-- The two singular endpoints of the example differ on the point at time zero. -/
example : initialMap.{u} ≠ finalMap.{u} := by
  intro h
  have he := congrArg (fun f : interval.{u} ⟶ cgSingular.obj liftedInterval.{u} =>
    (singularAdjoint f (intervalChart.symm (ULift.up 0))).down) h
  rw [initialMap_adjoint, finalMap_adjoint] at he
  change (intervalChart (intervalChart.symm (ULift.up 0))).down = 1 at he
  rw [Homeomorph.apply_symm_apply] at he
  exact zero_ne_one he

/-- The continuous round trip recovers a homotopy that takes both values at the same source point. -/
example : ∃ H : SSet.Homotopy initialMap.{u} finalMap.{u},
    let x := intervalChart.symm (ULift.up 0)
    (singularHomotopyEquiv _ _ H) (0, x) = ULift.up 0 ∧
      (singularHomotopyEquiv _ _ H) (1, x) = ULift.up 1 := by
  let e := singularHomotopyEquiv initialMap.{u} finalMap.{u}
  refine ⟨e.symm intervalHomotopy, ?_⟩
  change e (e.symm intervalHomotopy) _ = _ ∧ e (e.symm intervalHomotopy) _ = _
  rw [e.apply_symm_apply]
  change (ULift.up (max 0 (intervalChart (intervalChart.symm (ULift.up 0))).down) :
    ULift.{u + 1} I) = ULift.up 0 ∧
    ULift.up (max 1 (intervalChart (intervalChart.symm (ULift.up 0))).down) = ULift.up 1
  rw [Homeomorph.apply_symm_apply, max_self, max_eq_left zero_le_one]
  exact ⟨rfl, rfl⟩
