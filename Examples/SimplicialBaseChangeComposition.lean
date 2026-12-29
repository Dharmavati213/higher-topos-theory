module

import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open scoped Simplicial

namespace SimplicialBaseChangeCompositionExamples

private abbrev base := (Δ[2] : SSet.{0})
private abbrev walk := coherentIso.{0}
private abbrev face : (Δ[1] : SSet.{0}) ⟶ base := stdSimplex.δ (0 : Fin 3)
private abbrev point : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
private noncomputable abbrev projection : base ⊗ walk ⟶ base := fst _ _

private noncomputable def sectionMap : base ⟶ base ⊗ walk :=
  lift (𝟙 base) (SSet.const coherentIso.x₀)

private theorem sectionMap_projection : sectionMap ≫ projection = 𝟙 base :=
  CartesianMonoidalCategory.lift_fst _ _

private noncomputable abbrev nestedMap :=
  baseChangeMap (baseChangeMap_snd sectionMap_projection face) point

private noncomputable abbrev targetIso := pullbackLeftPullbackSndIso projection face point

private noncomputable def otherVertex : (Δ[0] : SSet.{0}) ⟶ base ⊗ walk :=
  lift (point ≫ face) (SSet.const coherentIso.x₁)

private noncomputable def otherFiberVertex :
    (Δ[0] : SSet.{0}) ⟶ pullback projection (point ≫ face) :=
  pullback.lift otherVertex (𝟙 _) (by
    rw [Category.id_comp]
    exact CartesianMonoidalCategory.lift_fst _ _)

-- The two tests select the final vertex of a proper standard edge of the triangle.
-- The section's strict fiber map misses the other walking-isomorphism vertex literally.
example :
    SimplicialMap.IsCategoricalEquivalence nestedMap ∧
      (nestedMap ≫ targetIso.hom) ≫ pullback.fst projection (point ≫ face) =
        pullback.fst (pullback.snd (𝟙 base) face) point ≫
          pullback.fst (𝟙 base) face ≫ sectionMap ∧
      (nestedMap ≫ targetIso.hom) ≫ pullback.snd projection (point ≫ face) =
        pullback.snd (pullback.snd (𝟙 base) face) point ∧
      ∀ z : (Δ[0] : SSet.{0}) ⟶ pullback (pullback.snd (𝟙 base) face) point,
        z ≫ (nestedMap ≫ targetIso.hom) ≠ otherFiberVertex := by
  have hProjection : categoricalEquivalences (pullback.snd projection (point ≫ face)) :=
    categoricalEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{0}).rlp.of_isPullback
        (IsPullback.of_hasPullback projection (point ≫ face))
        (coherentIso.rlp_cylinder_fst base))
  have hComposite : categoricalEquivalences (baseChangeMap sectionMap_projection (point ≫ face)) := by
    apply categoricalEquivalences.of_postcomp _ _ hProjection
    rw [baseChangeMap_snd]
    exact categoricalEquivalences.of_isIso _
  have hNat := baseChangeMap_comp_pullbackLeftPullbackSndIso sectionMap_projection face point
  have hFirst : (nestedMap ≫ targetIso.hom) ≫ pullback.fst projection (point ≫ face) =
      pullback.fst (pullback.snd (𝟙 base) face) point ≫
        pullback.fst (𝟙 base) face ≫ sectionMap := by
    rw [hNat, Category.assoc, baseChangeMap_fst, pullbackLeftPullbackSndIso_hom_fst_assoc]
  refine ⟨(isCategoricalEquivalence_baseChangeMap_iterated_iff sectionMap_projection face point).2
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hComposite), hFirst, ?_, ?_⟩
  · rw [hNat, Category.assoc, baseChangeMap_snd, pullbackLeftPullbackSndIso_hom_snd]
  · intro z h
    have hImage : (z ≫ (nestedMap ≫ targetIso.hom)) ≫
        pullback.fst projection (point ≫ face) ≫ snd base walk = SSet.const coherentIso.x₀ := by
      rw [← Category.assoc, Category.assoc z, hFirst]
      simp only [Category.assoc, sectionMap, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
    have hOther : otherFiberVertex ≫ pullback.fst projection (point ≫ face) ≫ snd base walk =
        SSet.const coherentIso.x₁ := by
      rw [otherFiberVertex, pullback.lift_fst_assoc, otherVertex, CartesianMonoidalCategory.lift_snd]
    have hw := congrArg (· ≫ pullback.fst projection (point ≫ face) ≫ snd base walk) h
    rw [hImage, hOther] at hw
    have hv := congrArg (fun m : (Δ[0] : SSet.{0}) ⟶ walk ↦
      WalkingIso.equivBool ((SSet.yonedaEquiv m).obj 0)) hw
    rw [yonedaEquiv_const, yonedaEquiv_const] at hv
    exact Bool.false_ne_true hv

end SimplicialBaseChangeCompositionExamples
