module

import HigherToposTheory.Chapter6.NToposGiraudAxioms

/-!
Examples for HTT Proposition 6.4.4.9 (i)–(iii).

The printed proof of (iii) forms a pushout square in `O_X = Fun(Δ¹, X)` whose
vertex `(i, j)` is the arrow `t ↦ σ(min(t, i), j)`. For the projection square
`σ(i, j) = j` of `Δ¹`, that square is a pushout in `Fun(Δ¹, Δ¹)` and it moves:
its corners `(0, 0)` and `(0, 1)` are the two distinct constant arrows.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.NToposGiraud HigherToposTheory.DisjointCoproductPullback
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace NToposGiraudExamples

/-- The arrow-category square of the projection square of `Δ¹` is a pushout. -/
example : IsPushoutSquare (arrowSquare (snd (Δ[1] : SSet.{0}) Δ[1])) :=
  isPushoutSquare_arrowSquare _ (by
    simpa using GiraudDisjointness.isPushoutSquare_snd_comp (𝟙 (Δ[1] : SSet.{0})))

/-- The arrow-category square moves: its corners `(0, 0)` and `(0, 1)` differ. -/
example : arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ squareLeftSide ≫
      arrowSquare (snd (Δ[1] : SSet.{0}) Δ[1]))) ≠
    arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ squareLeftSide ≫
      arrowSquare (snd (Δ[1] : SSet.{0}) Δ[1]))) := by
  intro h
  rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
    arrowVertexEquiv_comp_arrowSquare, arrowVertexEquiv_comp_arrowSquare, cube_snd] at h
  have := congrArg (fun f ↦ stdSimplex.obj₀Equiv
    (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f))) h
  simp [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at this
  exact absurd this (by decide)

/-- For `n = 1` the class is the class of monomorphisms, and for `n = ∞` it is
every arrow. -/
example {X : SSet.{0}} [X.Quasicategory] :
    efficiencyTruncatedEdges X 1 = truncatedEdges X (-1) ∧
      efficiencyTruncatedEdges X ⊤ = Set.univ :=
  ⟨rfl, rfl⟩

/-- Consumer form: under the hypotheses of HTT 6.4.4.9, a pushout square with
initial upper-left corner is a pullback square. -/
example (h5524 : PresentableHasPullbacks.{0, 1}) {n : WithTop ℕ} (hn : 1 ≤ n) {X : SSet.{1}}
    [X.Quasicategory] (hX : IsPresentableQuasicategory.{0, 1} X) (hN : IsExtendedNCategory n X)
    (hU : HasSmallUniversalColimits.{1, 0} X)
    (hLoc : IsLocalArrowClass.{1, 0} (efficiencyTruncatedEdges X n))
    (σ : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ X) (h0 : LeanFormalizations.Quasicategories.IsInitial X
      (upperLeftCorner σ)) (hσ : IsPushoutSquare σ) : IsPullbackSquare σ :=
  (htt6449_giraud_i_ii_iii h5524 hn hX hN hU hLoc).2.2 σ h0 hσ

end NToposGiraudExamples
