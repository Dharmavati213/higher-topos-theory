module

import HigherToposTheory.Chapter4.JoinParameterComparison
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
The first and last edges of Δ[3] extend over their join, yielding points in both
mapping objects of HTT Lemma 4.1.1.5.
-/

open CategoryTheory SSet
open CartesianMonoidalCategory (snd)
open MonoidalCategory
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory

namespace JoinParameterComparisonExamples

noncomputable section

private def firstEdge : (Δ[1] : SSet.{0}) ⟶ Δ[3] :=
  simplicialJoinInl Δ[1] Δ[1] ≫ (simplicialJoinStdIso 1 1).hom

private def lastEdge : (Δ[1] : SSet.{0}) ⟶ Δ[3] :=
  simplicialJoinInr Δ[1] Δ[1] ≫ (simplicialJoinStdIso 1 1).hom

example :
    stdSimplex.δ (0 : Fin 2) ≫ firstEdge ≠ stdSimplex.δ (1 : Fin 2) ≫ firstEdge ∧
    stdSimplex.δ (0 : Fin 2) ≫ lastEdge ≠ stdSimplex.δ (1 : Fin 2) ≫ lastEdge := by
  constructor
  · intro h
    simp only [firstEdge, simplicialJoinStdIso_inl] at h
    have hv := congrArg (fun f ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h
    change (1 : Fin 4) = 0 at hv
    exact (by decide : (1 : Fin 4) ≠ 0) hv
  · intro h
    simp only [lastEdge, simplicialJoinStdIso_inr] at h
    have hv := congrArg (fun f ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h
    change (3 : Fin 4) = 2 at hv
    exact (by decide : (3 : Fin 4) ≠ 2) hv

example : Nonempty (((Δ[0] : SSet.{0}) ⟶ joinLeftMapping firstEdge lastEdge) ×
    ((Δ[0] : SSet.{0}) ⟶ joinRightMapping firstEdge lastEdge)) := by
  let π := snd (Δ[0] : SSet.{0}) Δ[1]
  let e := (simplicialJoinStdIso.{0} 1 1).hom
  refine ⟨(joinLeftMappingHomEquiv firstEdge lastEdge Δ[0]).symm
        ⟨simplicialJoinBifunctor.map (π ×ₘ 𝟙 Δ[1]) ≫ e, ?_, ?_⟩,
      (joinRightMappingHomEquiv firstEdge lastEdge Δ[0]).symm
        ⟨simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ π) ≫ e, ?_, ?_⟩⟩
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    rfl
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    rfl
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    rfl
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    rfl

example : (joinLeftMapping firstEdge lastEdge).KanComplex ∧
    (joinRightMapping firstEdge lastEdge).KanComplex :=
  ⟨(joinParameterMappingComparison firstEdge lastEdge).1,
    (joinParameterMappingComparison firstEdge lastEdge).2.1⟩

end

end JoinParameterComparisonExamples
