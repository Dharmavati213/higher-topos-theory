import HigherToposTheory
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-! Orientation regression for HTT Definition 2.4.1.1 (from the independent review of #1640): for the nerve of the functor σ₀ : [2] → [1]
(0,1 ↦ 0, 2 ↦ 1), the edge 0 → 2 is classically coCartesian but not Cartesian.
The Book predicate must reject it. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CartesianEdgeOrientationTests

noncomputable section

abbrev p : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (0 : Fin 2))
-- edge 0 → 2 of Δ[2]
abbrev e02 : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
-- edge 1 → 2 of Δ[2]
abbrev e12 : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.δ (0 : Fin 3))

example : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0 ∧
    (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 := by decide
example : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = 1 ∧
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1 = 2 := by decide
example : (SimplexCategory.σ (0 : Fin 2)).toOrderHom 0 = 0 ∧
    (SimplexCategory.σ (0 : Fin 2)).toOrderHom 1 = 0 ∧
    (SimplexCategory.σ (0 : Fin 2)).toOrderHom 2 = 1 := by decide

theorem mapEq {m n : ℕ} (φ ψ : ⦋m⦌ ⟶ ⦋n⦌) (h : ∀ i, φ.toOrderHom i = ψ.toOrderHom i) :
    stdSimplex.{u}.map φ = stdSimplex.map ψ := by
  congr 1
  ext i : 3
  exact h i

theorem hw : stdSimplex.δ (0 : Fin 2) ≫ e02.{u} = stdSimplex.δ (0 : Fin 2) ≫ e12.{u} := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact mapEq _ _ (by decide)

abbrev d : (Λ[2, 2] : SSet.{u}) ⟶ Δ[2] := horn₂₂.isPushout.desc e12 e02 hw

theorem d_ι₀₂ : horn₂₂.ι₀₂ ≫ d.{u} = e12 := horn₂₂.isPushout.inl_desc _ _ _
theorem d_ι₁₂ : horn₂₂.ι₁₂ ≫ d.{u} = e02 := horn₂₂.isPushout.inr_desc _ _ _

theorem sqw : d.{u} ≫ p = (horn 2 2).ι ≫ p := by
  apply horn₂₂.isPushout.hom_ext
  · rw [← Category.assoc, d_ι₀₂, ← Category.assoc, horn.ι_ι]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact mapEq _ _ (by decide)
  · rw [← Category.assoc, d_ι₁₂, ← Category.assoc, horn.ι_ι]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact mapEq _ _ (by decide)

theorem not_cartesian_e02 : ¬ IsCartesianEdge p.{u} e02 := by
  intro h
  rw [isCartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCartesianEdge_iff_hasLift_lastOuterHorn] at h
  have sq : CommSq (d.{u} : (Λ[0 + 0 + 2, Fin.last (0 + 0 + 2)] : SSet.{u}) ⟶ Δ[2])
      (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι p p := ⟨sqw⟩
  obtain ⟨⟨⟨l, hl0, -⟩⟩⟩ := h 0 sq
    (by rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq]; exact d_ι₁₂)
  have hl : (horn 2 2).ι ≫ l = d.{u} := hl0
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ l = e12.{u} := by
    have e := horn.ι_ι.{u} (n := 1) (2 : Fin 3) (1 : Fin 3) (by decide)
    change horn₂₂.ι₀₂ ≫ (horn 2 2).ι = _ at e
    rw [← e, Category.assoc, hl, d_ι₀₂]
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ l = e02.{u} := by
    have e := horn.ι_ι.{u} (n := 1) (2 : Fin 3) (0 : Fin 3) (by decide)
    change horn₂₂.ι₁₂ ≫ (horn 2 2).ι = _ at e
    rw [← e, Category.assoc, hl, d_ι₁₂]
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.{u}.map_surjective l
  have h1' : SimplexCategory.δ (1 : Fin 3) ≫ φ = SimplexCategory.δ (0 : Fin 3) :=
    SSet.stdSimplex.{u}.map_injective (by rw [Functor.map_comp]; exact h1)
  have h0' : SimplexCategory.δ (0 : Fin 3) ≫ φ = SimplexCategory.δ (1 : Fin 3) :=
    SSet.stdSimplex.{u}.map_injective (by rw [Functor.map_comp]; exact h0)
  have a : φ.toOrderHom 0 = 1 := by
    have := congrArg (fun g => g.toOrderHom 0) h1'
    change φ.toOrderHom ((SimplexCategory.δ (1 : Fin 3)).toOrderHom 0) =
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 at this
    have e1 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0 := by decide
    have e2 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = 1 := by decide
    rwa [e1, e2] at this
  have b : φ.toOrderHom 1 = 0 := by
    have := congrArg (fun g => g.toOrderHom 0) h0'
    change φ.toOrderHom ((SimplexCategory.δ (0 : Fin 3)).toOrderHom 0) =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 at this
    have e1 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = 1 := by decide
    have e2 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0 := by decide
    rwa [e1, e2] at this
  have := φ.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
  rw [a, b] at this
  exact absurd this (by decide)


end

end CartesianEdgeOrientationTests
