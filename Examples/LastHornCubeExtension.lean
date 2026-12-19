module

import HigherToposTheory.Chapter5.LastHornCubeExtension
import Mathlib.Tactic.NormNum

open SSet Simplicial HigherToposTheory.LastHornCubeExtension
open HigherToposTheory.RealizedBooleanCube (boundaryCylinderHomeo boundaryCylinderWithLowerFace
  boundaryCylinderWithLowerFaceHomeo)
open scoped Topology unitInterval

namespace LastHornCubeExtensionExamples

noncomputable section

private def midpoint : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem midpoint_ne_zero : midpoint ≠ 0 := by
  intro h
  have hval := congrArg Subtype.val h
  norm_num [midpoint] at hval

private theorem midpoint_ne_one : midpoint ≠ 1 := by
  intro h
  have hval := congrArg Subtype.val h
  norm_num [midpoint] at hval

private def upperMidpoint : I^(Fin 2) :=
  Fin.snoc (fun _ : Fin 1 ↦ midpoint) 1

private def coordinate : C(I^(Fin 1), I) :=
  ⟨fun x ↦ x 0, continuous_apply 0⟩

private theorem upperMidpoint_notMem : upperMidpoint ∉ cylinderWithLowerFace 1 := by
  rintro (⟨i, hi | hi⟩ | hlast)
  · exact midpoint_ne_zero (by simpa only [upperMidpoint, Fin.init_snoc] using hi)
  · exact midpoint_ne_one (by simpa only [upperMidpoint, Fin.init_snoc] using hi)
  · exact zero_ne_one (by simpa only [upperMidpoint, Fin.snoc_last] using hlast.symm)

-- The interval coordinate extends over the lower edge of the square.
-- Its interior midpoint on the opposite face is outside the union.
example :
    extend 1 coordinate (lowerFace 1 (fun _ ↦ midpoint)) = midpoint ∧
      upperMidpoint ∉ cylinderWithLowerFace 1 ∧
      (extend 1 coordinate).comp (cylinderInclusion 1) =
        (coordinate.comp (ContinuousMap.subtypeVal _)).comp (cylinderProjection 1) :=
  ⟨extend_lowerFace coordinate _, upperMidpoint_notMem, extend_comp_cylinderInclusion rfl⟩

private def sidePoint (t : I) (ht : t = 0 ∨ t = 1) : boundaryCylinder 1 :=
  ⟨Fin.snoc (fun _ : Fin 1 ↦ t) midpoint, ⟨0, by simpa only [Fin.init_snoc] using ht⟩⟩

-- The realized map restricts along the actual cylinder inclusion and takes different
-- values at the two realized side midpoints.
example :
    ∃ (G : C(|(boundaryCylinderWithLowerFace.{0} 1 : SSet)|, I))
      (left right : |(HigherToposTheory.RealizedBooleanCube.boundaryCylinder.{0} 1 : SSet)|),
      G.comp (realizedCylinderInclusion 1) =
        realizedBoundaryMap 1 (coordinate.comp (ContinuousMap.subtypeVal _)) ∧
      G (realizedCylinderInclusion 1 left) = 0 ∧ G (realizedCylinderInclusion 1 right) = 1 := by
  let e : |(HigherToposTheory.RealizedBooleanCube.boundaryCylinder.{0} 1 : SSet)| ≃ₜ
      boundaryCylinder 1 := boundaryCylinderHomeo 1
  have h (t : I) (ht : t = 0 ∨ t = 1) :
      realizedExtend 1 coordinate (realizedCylinderInclusion 1 (e.symm (sidePoint t ht))) = t := by
    rw [realizedExtend_apply]
    rw [realizedCylinderInclusion_coordinates]
    change coordinate (Fin.init (cylinderInclusion 1 (e (e.symm (sidePoint t ht)))).val) = t
    rw [cylinderInclusion_val, e.apply_symm_apply]
    simp [sidePoint, coordinate, Fin.init_snoc]
  exact ⟨realizedExtend 1 coordinate, e.symm (sidePoint 0 (Or.inl rfl)),
    e.symm (sidePoint 1 (Or.inr rfl)), realizedExtend_comp_realizedCylinderInclusion rfl,
    h 0 (Or.inl rfl), h 1 (Or.inr rfl)⟩

end

end LastHornCubeExtensionExamples
