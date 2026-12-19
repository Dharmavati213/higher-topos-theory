module

import HigherToposTheory.Chapter1.CubeBoundaryExtension

open HigherToposTheory.CubeBoundarySphere
open scoped Topology unitInterval

namespace CubeBoundaryExtensionExamples

noncomputable section

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private def leftMidpoint : Cube.boundary (Fin 2) :=
  ⟨Fin.cases 0 (fun _ ↦ half), ⟨0, Or.inl rfl⟩⟩

private def rightMidpoint : Cube.boundary (Fin 2) :=
  ⟨Fin.cases 1 (fun _ ↦ half), ⟨0, Or.inr rfl⟩⟩

private def firstCoordinate : C(Cube.boundary (Fin 2), ULift.{1} ℝ) :=
  ⟨fun x ↦ ULift.up (x.val 0).val, continuous_uliftUp.comp
    (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))⟩

-- A free nullhomotopy gives an extension of the nonconstant first coordinate
-- with exact restriction and distinct values at the two side midpoints.
example : ∃ g : C(I^(Fin 2), ULift.{1} ℝ),
    g.comp (ContinuousMap.subtypeVal _) = firstCoordinate ∧
      (g leftMidpoint.val).down = 0 ∧ (g rightMidpoint.val).down = 1 := by
  let f := firstCoordinate.comp (ContinuousMap.ofClass (cubeBoundaryToSphere 1).symm)
  have h : f.Homotopic (ContinuousMap.const _ (ULift.up 0)) := by
    refine ⟨{
      toFun := fun p ↦ ULift.up ((1 - p.1.val) * (f p.2).down)
      continuous_toFun := continuous_uliftUp.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_uliftDown.comp (f.continuous.comp continuous_snd)))
      map_zero_left := fun x ↦ ULift.ext (by change (1 - 0) * (f x).down = _; simp)
      map_one_left := fun x ↦ ULift.ext (by change (1 - 1) * (f x).down = 0; simp) }⟩
  obtain ⟨g, hg⟩ :=
    (homotopic_const_iff_exists_cube_extension 1 firstCoordinate).1 ⟨ULift.up 0, h⟩
  exact ⟨g, hg, congrArg ULift.down (DFunLike.congr_fun hg leftMidpoint),
    congrArg ULift.down (DFunLike.congr_fun hg rightMidpoint)⟩

private def lowerEndpoint : Cube.boundary (Fin 1) :=
  ⟨fun _ ↦ 0, ⟨0, Or.inl rfl⟩⟩

private def upperEndpoint : Cube.boundary (Fin 1) :=
  ⟨fun _ ↦ 1, ⟨0, Or.inr rfl⟩⟩

private instance : Finite (Cube.boundary (Fin 1)) :=
  Finite.of_surjective (fun b : Bool ↦ if b then upperEndpoint else lowerEndpoint) (by
    intro x
    obtain ⟨i, hi | hi⟩ := x.property
    · exact ⟨false, Subtype.ext (funext fun j ↦ hi.symm.trans (congrArg x.val (Subsingleton.elim i j)))⟩
    · exact ⟨true, Subtype.ext (funext fun j ↦ hi.symm.trans (congrArg x.val (Subsingleton.elim i j)))⟩)

private def endpointValues : C(Cube.boundary (Fin 1), Bool) :=
  ⟨fun x ↦ if x.val 0 = 0 then false else true, continuous_of_discreteTopology⟩

-- The two endpoints are sent to distinct points of a discrete space, so no
-- extension over the interval exists and the transported map is not nullhomotopic.
example : (¬ ∃ g : C(I^(Fin 1), Bool), g.comp (ContinuousMap.subtypeVal _) = endpointValues) ∧
    ¬ (∃ y : Bool,
      (endpointValues.comp (ContinuousMap.ofClass (cubeBoundaryToSphere 0).symm)).Homotopic
        (ContinuousMap.const _ y)) := by
  have noExtension : ¬ ∃ g : C(I^(Fin 1), Bool),
      g.comp (ContinuousMap.subtypeVal _) = endpointValues := by
    rintro ⟨g, hg⟩
    have hLower : g lowerEndpoint.val = false := by
      simpa [endpointValues, lowerEndpoint, ContinuousMap.subtypeVal] using
        DFunLike.congr_fun hg lowerEndpoint
    have hUpper : g upperEndpoint.val = true := by
      simpa [endpointValues, upperEndpoint, ContinuousMap.subtypeVal] using
        DFunLike.congr_fun hg upperEndpoint
    have hEndpoints := TotallyDisconnectedSpace.eq_of_continuous g g.continuous
      lowerEndpoint.val upperEndpoint.val
    rw [hLower, hUpper] at hEndpoints
    exact Bool.noConfusion hEndpoints
  exact ⟨noExtension, fun h ↦
    noExtension ((homotopic_const_iff_exists_cube_extension 0 endpointValues).1 h)⟩

end

end CubeBoundaryExtensionExamples
