module

import HigherToposTheory.Chapter3.CartesianCylinderEndpoint
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory HigherToposTheory.SimplicialSliceCylinder
open scoped Simplicial

namespace CartesianCylinderEndpointExamples

private abbrev point := (Δ[0] : SSet.{0})
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev walk := coherentIso.{0}

private noncomputable abbrev projection : interval ⊗ walk ⟶ interval := fst _ _
private abbrev forward : interval ⟶ walk := SSet.yonedaEquiv.symm coherentIso.hom.edge
private noncomputable def family : interval ⊗ interval ⟶ interval ⊗ walk :=
  lift (fst _ _) (snd _ _ ≫ forward)

private theorem forward_at_zero :
    forward.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ := by
  have h : (stdSimplex.δ (1 : Fin 2) : point ⟶ interval) ≫ forward =
      SSet.const coherentIso.x₀ := by
    rw [forward, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
      SSet.yonedaEquiv_symm_zero]
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

private theorem forward_at_one :
    forward.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁ := by
  have h : (stdSimplex.δ (0 : Fin 2) : point ⟶ interval) ≫ forward =
      SSet.const coherentIso.x₁ := by
    rw [forward, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
      SSet.yonedaEquiv_symm_zero]
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

-- The horizontal edge projects to the standard nondegenerate arrow at both
-- times. Each vertical edge projects to the forward walking-isomorphism edge.
example :
    IsCartesianEdge projection (SSet.ι₀ ≫ family) ∧
      SSet.ι₀ ≫ family = lift (𝟙 interval) (SSet.const coherentIso.x₀) ∧
      SSet.ι₁ ≫ family = lift (𝟙 interval) (SSet.const coherentIso.x₁) ∧
      (∀ x : interval _⦋0⦌,
        lift (SSet.const x) (𝟙 interval) ≫ family = lift (SSet.const x) forward) ∧
      SSet.ι₀ ≫ family ≠ SSet.ι₁ ≫ family := by
  have hRight : IsRightFibration projection := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  obtain ⟨hCart, hEdges⟩ :=
    (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge projection).1 hRight
  have hStart : SSet.ι₀ ≫ family = lift (𝟙 interval) (SSet.const coherentIso.x₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [family, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₀_fst]
    · simp only [family, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₀_snd_assoc,
        SSet.const_comp, forward_at_zero]
  have hFinish : SSet.ι₁ ≫ family = lift (𝟙 interval) (SSet.const coherentIso.x₁) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [family, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₁_fst]
    · simp only [family, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₁_snd_assoc,
        SSet.const_comp, forward_at_one]
  have hInitial := isCartesianEdge_timeZero_of_timeOne hCart family (fun _ ↦ hEdges _)
    (𝟙 interval) (by simpa only [Category.id_comp] using hEdges (SSet.ι₁ ≫ family))
  refine ⟨by simpa only [Category.id_comp] using hInitial, hStart, hFinish, ?_, ?_⟩
  · intro x
    apply CartesianMonoidalCategory.hom_ext <;> simp [family]
  · intro h
    rw [hStart, hFinish] at h
    have hProj := congrArg (· ≫ snd interval walk) h
    simp only [CartesianMonoidalCategory.lift_snd] at hProj
    let start : point ⟶ interval := stdSimplex.δ (1 : Fin 2)
    have atStart := congrArg (start ≫ ·) hProj
    simp only [SSet.comp_const] at atStart
    have hVertices := congrArg (fun f : point ⟶ walk ↦
      WalkingIso.equivBool ((SSet.yonedaEquiv f).obj 0)) atStart
    simp only [SSet.yonedaEquiv_const] at hVertices
    exact Bool.false_ne_true hVertices

end CartesianCylinderEndpointExamples
