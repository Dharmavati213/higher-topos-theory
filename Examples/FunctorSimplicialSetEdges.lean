module

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges

/-! The walking arrow, viewed as a homotopy between the two maps from the
point, gives an edge of `Fun(Δ⁰, Δ¹)` between two distinct vertices. -/

open CategoryTheory HigherToposTheory SSet
open CartesianMonoidalCategory (snd)
open scoped Simplicial

private noncomputable abbrev vertex (i : Fin 2) : functorSimplicialSet (Δ[0] : SSet.{0}) Δ[1] _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv _ _).symm (stdSimplex.δ i)

/-- The projection `Δ⁰ × Δ¹ ⟶ Δ¹` is a homotopy from the inclusion of the
initial vertex to the inclusion of the final vertex. -/
private noncomputable def arrowHomotopy :
    SSet.Homotopy (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) (stdSimplex.δ 0) where
  h := snd _ _
  h₀ := by
    change ι₀ ≫ snd _ _ = _
    rw [ι₀_snd, stdSimplex.δ_one_eq_const]
    rfl
  h₁ := by
    change ι₁ ≫ snd _ _ = _
    rw [ι₁_snd, stdSimplex.δ_zero_eq_const]
    rfl
  rel := ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).isInitialObj
    (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _

example : ∃ e : SSet.Edge (vertex 1) (vertex 0),
    (functorSimplicialSetEdgeEquiv _ _ e).h = snd _ _ ∧ vertex 1 ≠ vertex 0 := by
  refine ⟨(functorSimplicialSetEdgeEquiv _ _).symm arrowHomotopy, ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    rfl
  · intro h
    have he := (functorSimplicialSetVertexEquiv _ _).symm.injective h
    have hn := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
      stdSimplex.obj₀Equiv (yonedaEquiv f)) he
    have : (0 : Fin 2) = 1 := by
      simpa only [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, yonedaEquiv_const,
        Equiv.apply_symm_apply] using hn
    exact (by decide : (0 : Fin 2) ≠ 1) this
