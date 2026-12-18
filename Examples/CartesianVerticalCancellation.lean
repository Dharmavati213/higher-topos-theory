module

import HigherToposTheory.Chapter2.CartesianVerticalCancellation
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open scoped Simplicial

namespace CartesianVerticalCancellationExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev walk := coherentIso.{0}
private abbrev forward : interval ⟶ walk := SSet.yonedaEquiv.symm coherentIso.hom.edge
private noncomputable abbrev projection : interval ⊗ walk ⟶ interval := fst _ _

private noncomputable def triangle : (Δ[2] : SSet.{0}) ⟶ interval ⊗ walk :=
  lift (stdSimplex.σ 0) (stdSimplex.σ 1 ≫ forward)

private theorem forward_endpoints_ne :
    stdSimplex.δ (1 : Fin 2) ≫ forward ≠ stdSimplex.δ (0 : Fin 2) ≫ forward := by
  intro h
  have hVertices := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ walk ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv f).obj 0)) h
  simp only [forward, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
    coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const] at hVertices
  exact Bool.false_ne_true hVertices

-- The base triangle is the standard arrow degenerated at its source. The
-- first edge traverses the walking isomorphism within that source fiber.
example :
    IsCartesianEdge projection (stdSimplex.δ 0 ≫ triangle) ∧
      triangle ≫ projection = stdSimplex.σ 0 ∧
      stdSimplex.δ 0 ≫ triangle ≫ projection = 𝟙 interval ∧
      stdSimplex.δ 2 ≫ triangle ≫ snd interval walk = forward ∧
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ 2 ≫ triangle ≠
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 2 ≫ triangle := by
  have hRight : IsRightFibration projection := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  obtain ⟨hCart, hEdges⟩ :=
    (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge projection).1 hRight
  have hProj : triangle ≫ projection = stdSimplex.σ 0 :=
    CartesianMonoidalCategory.lift_fst _ _
  have hLast : stdSimplex.δ 0 ≫ triangle ≫ projection = 𝟙 interval := by
    rw [hProj, stdSimplex_δ_zero_comp_σ_zero]
  have hBase : triangle ≫ projection = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫
      triangle ≫ projection := by rw [hLast, Category.comp_id, hProj]
  have hFirst : stdSimplex.δ 2 ≫ triangle ≫ snd interval walk = forward := by
    have hδ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 interval :=
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    rw [triangle, CartesianMonoidalCategory.lift_snd, ← Category.assoc, hδ, Category.id_comp]
  refine ⟨hCart.isCartesianEdge_last_of_vertical_first_of_long triangle hBase
    (hEdges _) (hEdges _), hProj, hLast, hFirst, fun h ↦ ?_⟩
  have he := congrArg (· ≫ snd interval walk) h
  apply forward_endpoints_ne
  simpa only [Category.assoc, hFirst] using he

end CartesianVerticalCancellationExamples
