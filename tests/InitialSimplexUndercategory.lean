import HigherToposTheory

/-!
Root-import regressions for HTT Lemma 4.2.3.3
(`HigherToposTheory.Chapter4.InitialSimplexUndercategory`). Run with
`lake env lean -DwarningAsError=true tests/InitialSimplexUndercategory.lean` after building the
Book.

* **The identity simplex of `Δ[1]`.** Vertex `0` of `Δ[1]` is initial, so restricting
  `Δ[1]_{σ/}` to the boundary of `σ = 𝟙 Δ[1]` is a trivial Kan fibration.
* **The empty boundary.** For `n = 0` the same holds for the vertex `0 : Δ[0] ⟶ Δ[1]`.
  For the vertex `1`, which is not initial, the restriction is not a trivial Kan fibration,
  so the hypothesis cannot be dropped.
* **Nerves.** In the nerve of a small category, a simplex starting at an initial object
  satisfies the hypothesis through HTT Example 1.2.12.7.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace InitialSimplexUndercategoryTests
noncomputable section

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (i : Fin 2) := (SSet.const (vertex.{u} i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

/-! ### The identity simplex of `Δ[1]` -/

example : trivialKanFibrations (simplicialUndercategoryChange
    (r := (boundary 1).ι ≫ 𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) (boundary 1).ι
      (𝟙 _) (by simp)) :=
  trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isHInitial _
    isHInitial_stdSimplex_zero

/-! ### The empty boundary -/

private theorem point_app (i : Fin 2) :
    (point.{u} i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vertex i := rfl

example : trivialKanFibrations (simplicialUndercategoryChange
    (r := (boundary 0).ι ≫ point.{u} 0) (point 0) (boundary 0).ι (𝟙 _) (by simp)) :=
  trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isHInitial _
    (by rw [point_app]; exact isHInitial_stdSimplex_zero)

/-- At the vertex `1` the restriction to the empty boundary is not a trivial Kan fibration:
composing with the inverse of the projection of the empty diagram would make the projection
from `Δ[1]_{1/}` one, and vertex `1` would be initial. -/
example : ¬ trivialKanFibrations (simplicialUndercategoryChange
    (r := (boundary 0).ι ≫ point.{u} 1) (point 1) (boundary 0).ι (𝟙 _) (by simp)) := by
  intro h
  have hK : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  have : IsIso (simplicialUndercategoryProjection ((boundary 0).ι ≫ point.{u} 1)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial hK _
  have hc := simplicialUndercategoryChange_projection (point.{u} 1) (boundary 0).ι (𝟙 _)
    (r := (boundary 0).ι ≫ point 1) (by simp)
  rw [Category.comp_id (simplicialUndercategoryProjection _)] at hc
  have hp : trivialKanFibrations (simplicialUndercategoryProjection (point.{u} 1)) := by
    rw [← hc]
    refine (trivialKanFibrations_iff _).2 fun m ↦ ?_
    have := (trivialKanFibrations_iff _).1 h m
    infer_instance
  exact not_isHInitial_stdSimplex_one ((SimplicialMap.isHInitial_iff_isInitial _).2
    ((isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).2 hp))

/-! ### Nerves -/

/-- A simplex of a nerve whose vertex `0` is an initial object of the category. -/
example {C : Type u} [SmallCategory C] {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ nerve C)
    (h : Limits.IsInitial (nerveEquiv (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) :
    trivialKanFibrations (simplicialUndercategoryChange
      (r := (boundary n).ι ≫ σ) σ (boundary n).ι (𝟙 _) (by simp)) := by
  apply trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isInitial
  have hx := (isInitial_nerve_iff_nonempty_isInitial _).2 ⟨h⟩
  have he := (nerveEquiv (C := C)).symm_apply_apply
    (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  exact he ▸ hx

end

end InitialSimplexUndercategoryTests
