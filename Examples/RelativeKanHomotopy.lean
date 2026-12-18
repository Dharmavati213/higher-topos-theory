module

import HigherToposTheory.Chapter1.RelativeKanHomotopy
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial Topology SSet.modelCategoryQuillen

namespace RelativeKanHomotopyExamples

noncomputable section

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev K := coherentIso.{0}
private abbrev product := interval ⊗ K

private def leftEndpoint : point ⟶ interval := stdSimplex.δ (1 : Fin 2)
private def projection : product ⟶ interval := fst _ _
private def secondProjection : product ⟶ K := snd _ _
private def corner (v : K _⦋0⦌) : point ⟶ product := lift leftEndpoint (SSet.const v)

-- Both corners project to the same vertex of the interval, but the map to the
-- walking isomorphism distinguishes them. Thus no strict factorization exists.
private theorem no_strict_factorization :
    ¬ ∃ f : interval ⟶ K, projection ≫ f = secondProjection := by
  rintro ⟨f, hf⟩
  have h (v : K _⦋0⦌) : (SSet.const v : point ⟶ K) = leftEndpoint ≫ f := by
    calc
      _ = corner v ≫ secondProjection := (lift_snd _ _).symm
      _ = _ := by rw [← hf, ← Category.assoc, corner, projection, lift_fst]
  apply coherentIso_x₀_ne_x₁
  simpa only [SSet.yonedaEquiv_const] using
    congrArg SSet.yonedaEquiv ((h coherentIso.x₀).trans (h coherentIso.x₁).symm)

-- The transport nevertheless gives a map from the interval and a continuous
-- homotopy fixed at the realized corner over the prescribed endpoint.
example :
    (¬ ∃ f : interval ⟶ K, projection ≫ f = secondProjection) ∧
    ∃ f : interval ⟶ K, leftEndpoint ≫ f = SSet.const coherentIso.x₀ ∧
      ContinuousMap.HomotopicRel (toTop.map (projection ≫ f)).hom (toTop.map secondProjection).hom
        (Set.range (toTop.map (corner coherentIso.x₀))) := by
  have : K.KanComplex :=
    (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
  have : Mono (corner coherentIso.x₀) := by
    constructor
    intro _ g h _
    exact stdSimplex.isTerminalObj₀.hom_ext g h
  have : Mono leftEndpoint := by
    constructor
    intro _ g h _
    exact stdSimplex.isTerminalObj₀.hom_ext g h
  have ht : IsIso (toKanHomotopyCategory.map projection) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (coherentIso.rlp_cylinder_fst interval)))
  have hs : IsIso (toKanHomotopyCategory.map (𝟙 point)) := by
    rw [toKanHomotopyCategory.map_id]
    infer_instance
  refine ⟨no_strict_factorization, exists_realizedHomotopyRel_of_kanClass_pair
    (corner coherentIso.x₀) leftEndpoint (𝟙 point) projection ?_ hs ht
      (SSet.const coherentIso.x₀) secondProjection ?_⟩
  · rw [Category.id_comp]
    exact lift_fst _ _
  · rw [Category.id_comp]
    exact lift_snd _ _

end

end RelativeKanHomotopyExamples
