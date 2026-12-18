module

import HigherToposTheory.Chapter3.CartesianInverseComparisonTriangles
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open scoped Simplicial

namespace CartesianInverseComparisonTrianglesExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev walk := coherentIso.{0}
private abbrev forward : interval ⟶ walk := SSet.yonedaEquiv.symm coherentIso.hom.edge
private noncomputable abbrev projection : interval ⊗ walk ⟶ interval := fst _ _

private noncomputable def liftTarget : (Δ[0] : SSet.{0}) ⟶ interval ⊗ walk :=
  lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2) ≫ forward)

private noncomputable def horizontal : interval ⟶ interval ⊗ walk :=
  lift (𝟙 interval) (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ forward)

private noncomputable def vertical : interval ⟶ interval ⊗ walk :=
  lift (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) forward

private theorem vertex_comp_degeneracy (i : Fin 2) :
    stdSimplex.δ.{0} i ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem forward_endpoints_ne :
    stdSimplex.δ (1 : Fin 2) ≫ forward ≠ stdSimplex.δ (0 : Fin 2) ≫ forward := by
  intro h
  have hVertices := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ walk ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv f).obj 0)) h
  simp only [forward, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
    coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const] at hVertices
  exact Bool.false_ne_true hVertices

-- The horizontal edge traverses the base interval at the target object of the walking
-- isomorphism. The supplied comparison edge traverses that isomorphism in the terminal fiber.
example :
    horizontal ≫ projection = 𝟙 interval ∧
    stdSimplex.δ (1 : Fin 2) ≫ vertical ≠ stdSimplex.δ (0 : Fin 2) ≫ vertical ∧
    ∃ (t₁ t₂ : (Δ[2] : SSet.{0}) ⟶ interval ⊗ walk),
      stdSimplex.δ 0 ≫ t₁ = vertical ∧ t₁ ≫ projection = stdSimplex.σ 1 ∧
      stdSimplex.δ 0 ≫ t₂ = horizontal ∧ t₂ ≫ projection = stdSimplex.σ 0 ∧
      stdSimplex.δ 1 ≫ t₂ = stdSimplex.δ 1 ≫ t₁ ∧
      IsCartesianEdge projection (stdSimplex.δ 2 ≫ t₂) := by
  have hRight : IsRightFibration projection := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  obtain ⟨hCart, hEdges⟩ :=
    (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge projection).1 hRight
  have hHorizontal : horizontal ≫ projection = 𝟙 interval :=
    CartesianMonoidalCategory.lift_fst _ _
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ vertical = liftTarget := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [vertical, liftTarget, Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [← Category.assoc, vertex_comp_degeneracy, Category.id_comp]
    · simp only [vertical, liftTarget, Category.assoc, CartesianMonoidalCategory.lift_snd]
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ vertical = stdSimplex.δ (0 : Fin 2) ≫ horizontal := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [vertical, horizontal, Category.assoc, CartesianMonoidalCategory.lift_fst,
        Category.comp_id]
      rw [← Category.assoc, vertex_comp_degeneracy, Category.id_comp]
    · simp only [vertical, horizontal, Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc, vertex_comp_degeneracy, Category.id_comp]
  have hVertical : vertical ≫ projection =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ horizontal ≫ projection := by
    rw [hHorizontal, Category.comp_id]
    exact CartesianMonoidalCategory.lift_fst _ _
  have hDistinct : stdSimplex.δ (1 : Fin 2) ≫ vertical ≠
      stdSimplex.δ (0 : Fin 2) ≫ vertical := by
    intro h
    apply forward_endpoints_ne
    simpa only [vertical, Category.assoc, CartesianMonoidalCategory.lift_snd] using
      congrArg (· ≫ snd interval walk) h
  obtain ⟨_, t₁, t₂, _, _, _, _, ht₁last, ht₁base, _, ht₂last, ht₂long, ht₂base, hFirst, _⟩ :=
    hCart.exists_cartesian_comparison_triangles hCart (Category.id_comp _)
      (fun a ha ↦ by simpa only [Category.comp_id] using ha) (hEdges horizontal) (hEdges vertical)
      (by simpa only [Category.comp_id] using hSource) hTarget hVertical
  rw [hHorizontal, Category.comp_id] at ht₁base ht₂base
  exact ⟨hHorizontal, hDistinct, t₁, t₂, ht₁last, ht₁base, ht₂last, ht₂base, ht₂long, hFirst⟩

end CartesianInverseComparisonTrianglesExamples
