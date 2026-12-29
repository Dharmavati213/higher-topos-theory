import HigherToposTheory.Chapter4.DiagramDecompositionOrdinalJoin

/-!
Examples for the extension step towards the second assertion of HTT Proposition
4.2.3.4 (`HigherToposTheory.Chapter4.DiagramDecompositionOrdinalJoin`). Run with
`lake env lean -DwarningAsError=true Examples/DiagramDecompositionOrdinalJoin.lean` after building
the Book.

* **A cell outside `X₀`.** For `m = 0` and an object `I`, the edge `I → 0` of `I ⋆ [0]` is a
  nondegenerate simplex outside `X₀` whose faces lie in `X₀`. So the extension step adjoins it,
  and `K′_{X₀} ⊆ K′_{X₀ ∪ (I → 0)}` is a pushout of `K_I ⋆ ∂Δ[1] ⊆ K_I ⋆ Δ[1]`.
* **The diagram on `I ⋆ [m]`.** `F′` sends the edge from an object `I` to an object of `[m]` to
  `π_I`.
-/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial

universe u

namespace DiagramDecompositionOrdinalJoinTests

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-! ### A cell outside `X₀` -/

/-- The edge `I → 0` of `I ⋆ [0]`. -/
abbrev edge (i : I) : ComposableArrows (JoinOrdinal I 0) 1 :=
  ComposableArrows.mk₁ (Join.edge i ⟨0⟩)

theorem edge_not_mem (i : I) : edge i ∉ (joinBoundary I 0).obj (op ⦋1⦌) := by
  rintro (h | ⟨j, h⟩)
  · obtain ⟨j, hj⟩ := h 0
    cases hj
  · exact h 1 (congrArg Join.right (ULift.ext
      (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _)))

theorem edge_nonDegenerate (i : I) : edge i ∈ (nerve (JoinOrdinal I 0)).nonDegenerate 1 := by
  rintro ⟨m, hm, f, τ, h⟩
  obtain rfl : m = 0 := by omega
  have h₀ := congrArg (fun c : ComposableArrows (JoinOrdinal I 0) 1 ↦ c.obj 0) h
  have h₁ := congrArg (fun c : ComposableArrows (JoinOrdinal I 0) 1 ↦ c.obj 1) h
  change τ.obj (f.toOrderHom 0) = Join.left i at h₀
  change τ.obj (f.toOrderHom 1) = Join.right ⟨0⟩ at h₁
  rw [@Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) (f.toOrderHom 1)
    (f.toOrderHom 0), h₀] at h₁
  cases h₁

/-- A proper face of the edge, or a degeneracy of one, stays at one end: it lies in `[0]` or
misses its vertex. -/
theorem facesIn_edge (i : I) : FacesIn (joinBoundary I 0) (edge i) := by
  intro m f hf
  obtain ⟨v, hv⟩ : ∃ v, ∀ k, f.toOrderHom k ≠ v := by
    by_contra h
    push Not at h
    exact hf h
  have two : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases two v with rfl | rfl
  · refine Or.inl fun k ↦ ⟨⟨0⟩, ?_⟩
    change (edge i).obj (f.toOrderHom k) = _
    rw [(two _).resolve_left (hv k)]
    rfl
  · refine Or.inr ⟨⟨0⟩, fun k h ↦ ?_⟩
    change (edge i).obj (f.toOrderHom k) = _ at h
    rw [(two _).resolve_right (hv k)] at h
    cases h

/-- Adjoining the edge `I → 0` to `K′_{X₀}` is a pushout of `K_I ⋆ ∂Δ[1] ⊆ K_I ⋆ Δ[1]`. -/
example (i : I) :
    IsPushout (cellBoundaryLift (joinDiagram 0 F) (edge i) (facesIn_edge i))
      (concreteJoinMapRight (SSet.boundary 1).ι)
      (SSet.Subcomplex.homOfLE (decompositionSubcomplex_mono (F := joinDiagram 0 F) le_sup_left))
      (cellLift (joinDiagram 0 F) (edge i)) :=
  isPushout_cell _ (edge_not_mem i) (edge_nonDegenerate i) (facesIn_edge i)

/-! ### The diagram on `I ⋆ [m]` -/

example (m : ℕ) (i : I) (j : ULift.{u} (Fin (m + 1))) :
    ((joinDiagram m F).map (Join.edge i j)).left = (F.obj i).hom := rfl

end

end DiagramDecompositionOrdinalJoinTests
