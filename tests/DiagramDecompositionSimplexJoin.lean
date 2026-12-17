import HigherToposTheory

/-!
Root-import regressions for the identification `K_F ⋆ Δ[m] ≅ K_{F′}`
(`HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin`), used by the Book's variant route
for the second assertion of HTT Proposition 4.2.3.4. Run with
`lake env lean -DwarningAsError=true tests/DiagramDecompositionSimplexJoin.lean` after building
the Book.

* **On `K ⋆ Δ[m]` the comparison is the cell of `[m]`.** Restricted along `K ⊆ K_F`, the
  comparison is the cell `K ⋆ Δ[m] → K_{F′}` of the chain `0 → ⋯ → m` of `I ⋆ [m]`.
* **Vertices.** The comparison sends the vertex `j` of `Δ[m]` to the vertex `X_j` of `K_{F′}`. The
  coordinate of `K_{F′}` is `0` at the vertices of `I` and `1` at those of `[m]`.
-/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.DiagramDecomposition
open LeanFormalizations.Quasicategories (UniqueMixedSimplices)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace DiagramDecompositionSimplexJoinTests

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (m : ℕ) (F : I ⥤ Over K)

/-! ### On `K ⋆ Δ[m]` the comparison is the cell of `[m]` -/

example : simplicialJoinBifunctor.map (prefixInclusion F ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫
      joinComparison m F =
    concreteJoinComparison K Δ[m] ≫ cellMap (joinDiagram m F) (ordinalChain m) := by
  have hu : UniqueMixedSimplices (prefixInclusion F ≫ (joinDiagramHom m F).map)
      (ordinalInclusion m F) := fun _ _ x y ↦ by
    simpa only [Category.assoc] using uniqueMixedSimplices_joinDiagram m F (x ≫ prefixInclusion F) y
  have h₁ : simplicialJoinInl K Δ[m] ≫ simplicialJoinBifunctor.map
      (prefixInclusion F ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ joinComparison m F =
        prefixInclusion F ≫ (joinDiagramHom m F).map := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinInl_joinComparison]
  have h₂ : simplicialJoinInr K Δ[m] ≫ simplicialJoinBifunctor.map
      (prefixInclusion F ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ joinComparison m F = ordinalInclusion m F := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      simplicialJoinInr_joinComparison]
  have h₃ : simplicialJoinInl K Δ[m] ≫ concreteJoinComparison K Δ[m] ≫
      cellMap (joinDiagram m F) (ordinalChain m) =
        prefixInclusion F ≫ (joinDiagramHom m F).map :=
    (congrArg (· ≫ cellMap (joinDiagram m F) (ordinalChain m))
      (simplicialJoinInl_concreteJoinComparison (L := K) (Y := Δ[m]))).trans rfl
  have h₄ : simplicialJoinInr K Δ[m] ≫ concreteJoinComparison K Δ[m] ≫
      cellMap (joinDiagram m F) (ordinalChain m) = ordinalInclusion m F :=
    congrArg (· ≫ cellMap (joinDiagram m F) (ordinalChain m))
      (simplicialJoinInr_concreteJoinComparison (L := K) (Y := Δ[m]))
  exact hu.existsUnique.unique ⟨h₁, h₂⟩ ⟨h₃, h₄⟩

/-! ### Vertices -/

example (j : Fin (m + 1)) :
    (simplicialJoinInr _ _ ≫ joinComparison m F).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm j) = vertex (joinDiagram m F) (.right ⟨j⟩) := by
  rw [simplicialJoinInr_joinComparison]
  exact congrArg (CutFamily.Simplex.mk _ _) (ComposableArrows.ext₀ rfl)

example (i : I) : vertexLabel m F (vertex (joinDiagram m F) (.left i)) = 0 := rfl

example (j : ULift.{u} (Fin (m + 1))) :
    vertexLabel m F (vertex (joinDiagram m F) (.right j)) = 1 := rfl

end

end DiagramDecompositionSimplexJoinTests
