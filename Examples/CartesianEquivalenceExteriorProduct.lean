module

import HigherToposTheory.Chapter3.CartesianEquivalenceExteriorProduct
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter3.CartesianTrivialFibrations
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace CartesianEquivalenceExteriorProductExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso
private abbrev fixedFactor := MarkedSSetOver.mk (flat.obj (Δ[2] : SSet.{0})) (𝟙 _)
private abbrev projection : I ⊗ J ⟶ I := fst _ _

private theorem projection_rlp : (monomorphisms SSet.{0}).rlp projection :=
  coherentIso.rlp_cylinder_fst I

private theorem projection_cartesian : IsCartesianFibration projection ∧
    ∀ e : I ⟶ I ⊗ J, IsCartesianEdge projection e :=
  (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    (fun _ _ _ ↦ projection_rlp _ (monomorphisms.infer_property _))

private theorem identity_cartesian (K : SSet.{0}) : IsCartesianFibration (𝟙 K) :=
  isCartesianFibration_of_isIso _

private abbrev Source := MarkedSSetOver.mk (natural projection projection_cartesian.1) projection
private abbrev Target := MarkedSSetOver.mk (natural (𝟙 I) (identity_cartesian I)) (𝟙 I)

private def comparison : Source ⟶ Target :=
  (naturalOverHomEquiv projection_cartesian.1 (identity_cartesian I)).symm
    ⟨Over.homMk projection (Category.comp_id _), fun _ _ ↦ isCartesianEdge_of_isIso _ _⟩

private theorem comparison_equivalence : IsCartesianEquivalence comparison :=
  isCartesianEquivalence_of_rlp_cofibrationsOver _
    ((rlp_cofibrationsOver_iff _).2 ⟨projection_rlp, fun e _ ↦ projection_cartesian.2 e⟩)

private def sectionAt (v : J _⦋0⦌) : I ⟶ I ⊗ J := lift (𝟙 I) (SSet.const v)

private theorem comparison_not_iso : ¬ IsIso comparison := by
  intro hIso
  let : IsIso comparison := hIso
  have hMono : Mono projection :=
    inferInstanceAs (Mono ((Over.forget _ ⋙ MarkedSSet.forget).map comparison))
  let : Mono projection := hMono
  have h : sectionAt coherentIso.x₀ = sectionAt coherentIso.x₁ :=
    (cancel_mono projection).1 ((lift_fst _ _).trans (lift_fst _ _).symm)
  have hEndpoints := congrArg
    (fun k : I ⟶ I ⊗ J ↦ yonedaEquiv ((stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ I) ≫ k ≫ snd I J)) h
  exact coherentIso_x₀_ne_x₁ (by
    simpa only [sectionAt, Category.assoc, lift_snd, SSet.comp_const, SSet.yonedaEquiv_const]
      using hEndpoints)

-- The projection collapses distinct vertices in every fiber. The second
-- factor is the flat-marked triangle over itself.
example : ¬ IsIso comparison ∧
    IsCartesianEquivalence ((exteriorProduct fixedFactor).map comparison) :=
  ⟨comparison_not_iso, isCartesianEquivalence_exteriorProduct_of_natural fixedFactor
    projection_cartesian.1 (identity_cartesian I) comparison_equivalence⟩

private abbrev Flat := MarkedSSetOver.mk (flat.obj J) (𝟙 J)
private abbrev Natural := MarkedSSetOver.mk (natural (𝟙 J) (identity_cartesian J)) (𝟙 J)

private def sharpToNatural : sharp.obj J ≅ Natural.left where
  hom := ⟨𝟙 J, fun _ ↦ isCartesianEdge_of_isIso (𝟙 J) _⟩
  inv := (sharpHomEquiv Natural.left J).symm (𝟙 J)
  hom_inv_id := hom_ext (Category.id_comp (𝟙 J))
  inv_hom_id := hom_ext (Category.id_comp (𝟙 J))

private def completeMarking : Flat ⟶ Natural :=
  Over.homMk (flatToSharp.app J ≫ sharpToNatural.hom) (hom_ext (by
    change (𝟙 J ≫ 𝟙 J) ≫ 𝟙 J = 𝟙 J
    simp))

private theorem completeMarking_anodyne : markedAnodyne completeMarking.left := by
  let : J.KanComplex := (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
  exact markedAnodyne.comp_mem _ _ (markedAnodyne_flatToSharp J) (markedAnodyne.of_isIso _)

-- This comparison square adds the missing marking on the walking isomorphism.
example : IsCartesianEquivalence ((exteriorProduct fixedFactor).map completeMarking) :=
  isCartesianEquivalence_exteriorProduct_of_markedAnodyne_square fixedFactor
    (identity_cartesian J) (identity_cartesian J)
    (show CommSq completeMarking completeMarking (𝟙 Natural) (𝟙 Natural) from ⟨rfl⟩)
    completeMarking_anodyne (markedAnodyne.id_mem _)
    (isCartesianEquivalence_of_markedAnodyne _ completeMarking_anodyne)

end

end CartesianEquivalenceExteriorProductExamples
