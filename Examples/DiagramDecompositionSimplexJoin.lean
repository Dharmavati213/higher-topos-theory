import HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin

/-!
Examples for the identification `K_F ⋆ Δ[m] ≅ K_{F′}`
(`HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin`), used by the Book's variant route
for the second assertion of HTT Proposition 4.2.3.4. Run with
`lake env lean -DwarningAsError=true Examples/DiagramDecompositionSimplexJoin.lean` after building
the Book.

* **Vertices.** The comparison sends the vertex `j` of `Δ[m]` to the vertex `X_j` of `K_{F′}`. The
  coordinate of `K_{F′}` is `0` at the vertices of `I` and `1` at those of `[m]`.
-/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial CategoryTheory.Prod

universe u

namespace DiagramDecompositionSimplexJoinTests

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (m : ℕ) (F : I ⥤ Over K)

/-! ### Vertices -/

example (j : Fin (m + 1)) :
    (simplicialJoinInr _ _ ≫ joinComparison m F).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm j) = vertex (joinDiagram m F) (.right ⟨j⟩) := by
  rw [simplicialJoinInr_joinComparison]
  exact congrArg (CutFamily.Simplex.mk _ _) (ComposableArrows.ext₀ rfl)

example (i : I) : joinVertexLabel m F (vertex (joinDiagram m F) (.left i)) = 0 := rfl

example (j : ULift.{u} (Fin (m + 1))) :
    joinVertexLabel m F (vertex (joinDiagram m F) (.right j)) = 1 := rfl

end

end DiagramDecompositionSimplexJoinTests
