module

import HigherToposTheory.Chapter2.LocallyCartesianFiberwiseEquivalence
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

private noncomputable abbrev projection :
    ((Δ[1] : SSet.{0}) ⊗ coherentIso.{0}) ⟶ (Δ[1] : SSet.{0}) :=
  fst _ _

-- Forget the walking isomorphism over a base with a nondegenerate edge.
example : SimplicialMap.IsCategoricalEquivalence projection ∧
    ¬ Function.Injective (projection.app (op ⦋0⦌)) := by
  have hp : HigherToposTheory.IsRightFibration projection := by
    intro _ _ _
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge projection).1 hp).1
  have hC : IsLocallyCartesianFibration (projection ≫ 𝟙 (Δ[1] : SSet.{0})) := by
    rw [Category.comp_id]
    exact hCart.isLocallyCartesianFibration
  have hD := (isCartesianFibration_of_isIso (𝟙 (Δ[1] : SSet.{0}))).isLocallyCartesianFibration
  refine ⟨categoricalEquivalence_of_locallyCartesianFibration_vertexFibers projection (𝟙 _) hC hD
    (fun e _ ↦ (isCartesianEdge_of_isIso _ (e ≫ projection)).isLocallyCartesianEdge) ?_, ?_⟩
  · intro z
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalence_of_rlp_monomorphisms
    exact (monomorphisms SSet.{0}).rlp.of_isPullback
      (isPullback_baseChangeMap (p := projection ≫ 𝟙 _) rfl (SSet.const z))
      (coherentIso.rlp_cylinder_fst _)
  · let z : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let point₀ := lift (SSet.const z : (Δ[0] : SSet.{0}) ⟶ _) (SSet.const coherentIso.x₀)
    let point₁ := lift (SSet.const z : (Δ[0] : SSet.{0}) ⟶ _) (SSet.const coherentIso.x₁)
    intro hinj
    have h := hinj (a₁ := SSet.yonedaEquiv point₀) (a₂ := SSet.yonedaEquiv point₁) (by
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst])
    have hEndpoints := congrArg (fun f ↦ SSet.yonedaEquiv (SSet.yonedaEquiv.symm f ≫ snd _ _)) h
    simp only [Equiv.symm_apply_apply, point₀, point₁, CartesianMonoidalCategory.lift_snd,
      SSet.yonedaEquiv_const] at hEndpoints
    exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (x.obj 0)) hEndpoints)
