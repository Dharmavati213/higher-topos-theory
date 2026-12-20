module

import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber

/-! The strict fiber at the target of the walking arrow and the other
vertex of the left-adjoint value there. -/

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeNerve Limits Opposite
open scoped Simplicial

noncomputable section

private abbrev B := nerve (Fin 2)
private abbrev X : Over B := Over.mk (𝟙 B)
private abbrev target := (1 : Fin 2)
private abbrev source := (0 : Fin 2)

private def step : source ⟶ target := homOfLE (by decide)

private def edge : LeftAdjointSimplex X target (op ⦋1⦌) :=
  ⟨ComposableArrows.mk₁ step, ComposableArrows.mk₁ step, rfl, 𝟙 _⟩

-- The image of the original indexing edge in the slice starts at the
-- nonidentity arrow and ends at the terminal identity.
example :
    let τ : ComposableArrows (Over target) 1 :=
      (leftAdjointValueToOverNerve X target).app (op ⦋1⦌) edge
    τ.obj 0 = Over.mk step ∧ τ.obj 1 = Over.mk (𝟙 target) := by
  dsimp only
  rw [leftAdjointValueToOverNerve_app_obj, leftAdjointValueToOverNerve_app_obj]
  exact ⟨rfl, rfl⟩

private def targetFiberPoint : (Δ[0] : SSet.{0}) ⟶ pullback X.hom (nervePoint target) :=
  pullback.lift (nervePoint target) (𝟙 _) (by simp)

-- The fiber vertex uses the identity at the target of the walking arrow.
example :
    let v := (strictFiberToLeftAdjointValue X target).app (op ⦋0⦌) (SSet.yonedaEquiv targetFiberPoint)
    v.simplex = ComposableArrows.mk₀ target ∧ HEq v.hom (𝟙 target) := by
  dsimp only
  rw [strictFiberToLeftAdjointValue_app]
  refine ⟨?_, HEq.rfl⟩
  change (pullback.fst X.hom (nervePoint target)).app (op ⦋0⦌) (SSet.yonedaEquiv targetFiberPoint) = _
  have h : targetFiberPoint ≫ pullback.fst X.hom (nervePoint target) = nervePoint target :=
    pullback.lift_fst _ _ _
  rw [← SSet.yonedaEquiv_comp, h]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv _

-- The first face remembers the nonidentity arrow, so it is outside the image.
example :
    ¬ ∃ x : (pullback X.hom (nervePoint target)).obj (op ⦋0⦌),
      (strictFiberToLeftAdjointValue X target).app (op ⦋0⦌) x =
        edge.restrict (SimplexCategory.δ (1 : Fin 2)).op := by
  rintro ⟨x, hx⟩
  rw [strictFiberToLeftAdjointValue_app] at hx
  have h := congrArg (fun s : LeftAdjointSimplex X target (op ⦋0⦌) ↦ s.base.obj 0) hx
  exact (by decide : target ≠ source) h
