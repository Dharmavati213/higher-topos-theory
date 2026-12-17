module

import HigherToposTheory

/-!
Concrete instances of the simplicial set `K_F` of HTT Notation 4.2.3.1.

For `K` over itself, indexed by the terminal category, `K_F` is the right cone, and the edge from
a vertex of `K` to the cone vertex has the expected faces. For the collapse `Δ¹ → Δ⁰` the two
lifts of the vertex of `Δ⁰` give distinct edges with the same faces. So in general a mixed
simplex is not determined by its prefix and suffix faces, and `K_F` is not a join.
-/

open CategoryTheory Opposite SimplexCategory HigherToposTheory
open HigherToposTheory.DiagramDecomposition
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape)
open scoped Simplicial

universe u

namespace HigherToposTheory.DiagramDecomposition.Tests

noncomputable section

private theorem δ_one_eq_inl' : (δ 1 : ⦋0⦌ ⟶ ⦋1⦌) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by
  ext i : 3
  rw [Fin.fin_one_eq_zero i, AugmentedSimplexCategory.inl'_eval]
  rfl

private theorem δ_zero_eq_inr' : (δ 0 : ⦋0⦌ ⟶ ⦋1⦌) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
  ext i : 3
  rw [Fin.fin_one_eq_zero i, AugmentedSimplexCategory.inr'_eval]
  rfl

/-- For `K` over itself and the terminal category, `K_F` is the right cone `K^▷`. -/
example (K : SSet.{u}) : simplicialRightCone K ≅ decompositionSSet (pointDiagram K) :=
  asIso (coneComparison K)

/-- In the cone, the edge from a vertex `v` of `K` to the cone vertex has `v` and the cone vertex
as its faces. -/
example (K : SSet.{u}) (v : K _⦋0⦌) :
    let e : (decompositionSSet (pointDiagram K)) _⦋1⦌ :=
      ⟨.mixed 0 0, rfl, ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩, v⟩⟩
    (decompositionSSet (pointDiagram K)).δ 1 e = (prefixInclusion (pointDiagram K)).app _ v ∧
      (decompositionSSet (pointDiagram K)).δ 0 e = vertex (pointDiagram K) ⟨⟨⟩⟩ := by
  refine ⟨?_, ?_⟩
  · change (decompositionSSet _).map (δ 1).op _ = _
    rw [δ_one_eq_inl']
    exact restrict_inl_mixed (pointDiagram K) (p := 0) (q := 0) _ rfl
  · change (decompositionSSet _).map (δ 0).op _ = _
    rw [δ_zero_eq_inr']
    exact restrict_inr_mixed (pointDiagram K) (p := 0) (q := 0) _ rfl

/-- The collapse `Δ¹ → Δ⁰`, indexed by the terminal category. -/
abbrev collapse : Discrete PUnit.{1} ⥤ Over (Δ[0] : SSet.{0}) :=
  Functor.fromPUnit (Over.mk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[0]))

/-- The edge of `K_F` from the vertex of `Δ⁰` to `X`, lifted to the vertex `k` of `Δ¹`. -/
abbrev collapseEdge (k : Fin 2) : (decompositionSSet collapse) _⦋1⦌ :=
  ⟨.mixed 0 0, rfl, ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩, SSet.stdSimplex.obj₀Equiv.symm k⟩⟩

/-- The two lifts give distinct edges with the same two faces. -/
example : collapseEdge 0 ≠ collapseEdge 1 ∧
    (decompositionSSet collapse).δ 0 (collapseEdge 0) =
      (decompositionSSet collapse).δ 0 (collapseEdge 1) ∧
    (decompositionSSet collapse).δ 1 (collapseEdge 0) =
      (decompositionSSet collapse).δ 1 (collapseEdge 1) := by
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have h' := (MixedData.mk.inj (eq_of_heq (CutFamily.Simplex.mk.inj h).2)).2
    have := congrArg SSet.stdSimplex.obj₀Equiv (eq_of_heq h')
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact absurd this (by decide)
  · change (decompositionSSet _).map (δ 0).op _ = (decompositionSSet _).map (δ 0).op _
    rw [δ_zero_eq_inr']
    exact (restrict_inr_mixed collapse (p := 0) (q := 0) _ rfl).trans
      (restrict_inr_mixed collapse (p := 0) (q := 0)
        ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩, SSet.stdSimplex.obj₀Equiv.symm 1⟩ rfl).symm
  · change (decompositionSSet _).map (δ 1).op _ = (decompositionSSet _).map (δ 1).op _
    rw [δ_one_eq_inl']
    refine (restrict_inl_mixed collapse (p := 0) (q := 0) _ rfl).trans
      (Eq.trans ?_ (restrict_inl_mixed collapse (p := 0) (q := 0) _ rfl).symm)
    congr 1

end

end HigherToposTheory.DiagramDecomposition.Tests
