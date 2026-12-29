module

import HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import LeanFormalizations.Quasicategories.OvercategoryRightFibration

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

noncomputable section

private abbrev B := (Λ[2, 1] : SSet.{0})
private abbrev b := (horn.{0} 2 1).ι
private abbrev s : B _⦋0⦌ := innerHornTwoOneVertex 0
private abbrev t : (Δ[2] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev q := Straightening.sliceProjection t
private abbrev p := pullback.snd q b
private abbrev i := pullback.fst q b

-- Restrict the slice at the middle vertex of the full triangle to its inner horn.
-- The upper base has the missing composite edge. At the first vertex the actual
-- first-fiber map over the horn is a geometric weak equivalence.
example : ¬ B.Quasicategory ∧ rightFibrations p ∧
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj B)) s) := by
  let : (Δ[2] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 2
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection (SSet.const t)
  have h := IsPullback.of_hasPullback q b
  have hb : innerAnodyneExtensions b := innerAnodyneExtensions.horn_ι (by decide) (by decide)
  refine ⟨not_quasicategory_horn_two_one, rightFibrations.of_isPullback h hq,
    (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_iff_of_isPullback h hb hq s).2 ?_⟩
  let x := b.app (op ⦋0⦌) s
  let j := homMap (coherentRelativeConeIdentityIso q).hom
    (coherentRelativeConeIdentityIso_label q x) (coherentRelativeConeIdentityIso_apex q)
  let : IsIso j := CoherentWeight.isIso_homMap_iso (coherentRelativeConeIdentityIso q) _ _
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ j).1
  change simplicialGeometricWeakEquivalences
    (coherentFirstFiberComparison q (𝟙 (coherentRealization.obj Δ[2])) x ≫ j)
  have hcomp : coherentFirstFiberComparison q (𝟙 (coherentRealization.obj Δ[2])) x ≫ j =
      Straightening.fiberToStraightening coherentRealization coherentRealizationObjectsIso q x :=
    coherentFirstFiberComparison_identity_eq_shared q x
  rw [hcomp]
  exact simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection x t

-- The image inclusion of that restricted slice is a monomorphic right fibration
-- over the same horn. Its original marked first-fiber map is a weak equivalence.
private abbrev imageProjection := (Subcomplex.range p).ι

example : ¬ B.Quasicategory ∧ Mono imageProjection ∧ rightFibrations imageProjection ∧
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison imageProjection (𝟙 (coherentRealization.obj B)) s) := by
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection (SSet.const t)
  have hp := rightFibrations.of_isPullback (IsPullback.of_hasPullback q b) hq
  have h := rightFibrations_subcomplex_range p hp
  exact ⟨not_quasicategory_horn_two_one, inferInstance, h,
    simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_mono imageProjection h s⟩

-- This projection has a non-discrete contractible fiber over the same inner horn.
private abbrev projection : B ⊗ coherentIso.{0} ⟶ B := fst B coherentIso

example : ¬ B.Quasicategory ∧ ¬ Mono projection ∧ rightFibrations projection ∧
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison projection (𝟙 (coherentRealization.obj B)) s) := by
  have hProj : (monomorphisms SSet.{0}).rlp projection := coherentIso.rlp_cylinder_fst B
  have hp : rightFibrations projection := by
    rintro _ _ _ ⟨_, _⟩
    exact hProj _ inferInstance
  refine ⟨not_quasicategory_horn_two_one, ?_, hp,
    simplicialGeometricWeakEquivalences_coherentFirstFiberComparison projection hp s⟩
  intro h
  let : Mono projection := h
  let endpoint (x : coherentIso.{0} _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ B ⊗ coherentIso :=
    lift (SSet.const s) (SSet.const x)
  have he : endpoint coherentIso.x₀ = endpoint coherentIso.x₁ := by
    apply (cancel_mono projection).1
    simp [endpoint, projection]
  have hs := congrArg (· ≫ snd B coherentIso) he
  exact coherentIso_x₀_ne_x₁ (by
    simpa only [endpoint, CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv hs)

-- Both Boolean values lift the marked vertex of the horn. They give distinct sections of
-- the projection, and the first-fiber comparison is a weak equivalence at that vertex.
private abbrev twoPoints := (SimplicialObject.const (Type 0)).obj Bool
private abbrev twoPointProjection := fst B twoPoints

example : ¬ B.Quasicategory ∧ ¬ Mono twoPointProjection ∧
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison twoPointProjection (𝟙 (coherentRealization.obj B)) s) := by
  refine ⟨not_quasicategory_horn_two_one, ?_,
    simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_discreteProjection B Bool s⟩
  intro h
  let : Mono twoPointProjection := h
  let endpoint (a : Bool) : (Δ[0] : SSet.{0}) ⟶ B ⊗ twoPoints :=
    lift (SSet.const s) (SSet.const a)
  have he : endpoint false = endpoint true := by
    apply (cancel_mono twoPointProjection).1
    simp [endpoint, twoPointProjection]
  have hs := congrArg (· ≫ snd B twoPoints) he
  exact Bool.false_ne_true (by
    simpa only [endpoint, CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv hs)

end
